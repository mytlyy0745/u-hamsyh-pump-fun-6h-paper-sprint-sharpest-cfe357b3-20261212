// Pump.fun 6h paper sprint bot (agent-fun/replay/v2).
//
// The harness sends one hello line (capital, caps, fees, latency), then one
// batch per slot carrying that slot's events, marks, fills and account; this
// bot answers each batch with a list of orders (possibly empty). Orders
// decided on slot s fill at slot s + latency_slots, so every decision uses
// only information already seen and leaves headroom for the price to move.
//
// Strategy, in one paragraph: most fresh pump.fun coins bleed and the ~1.25%
// round-trip curve fee plus tx fees punish churn, so the bot trades three
// selective lanes with mechanical exits. (1) Momentum: a young curve that
// many distinct buyers have already pushed to a meaningful real reserve with
// buy-dominated flow and no single dominant wallet. (2) Dip-bounce: a curve
// that once held a large reserve, fell well off that peak, and shows buy
// flow returning. (3) Guardrail probes: tiny 0.012 SOL round trips on decent
// coins, paced so at least 20 distinct coins complete a >=0.01 SOL round
// trip even if the main lanes stay quiet. Exits are a hard stop-loss, a
// partial take-profit, a trailing stop once a position has run, a flow
// exit when sellers take over, and a time stop. Buy slippage is kept tight
// (a rejected order costs nothing, so a bad fill is simply refused and the
// signal may be retried), sell slippage is wide so exits always land.
// Everything is deterministic: no clock, no randomness, no network; ties in
// candidate ranking break on the mint string.

import { runBot, LAMPORTS_PER_SOL } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput } from './vendor/makefun-bot.ts';

const SOL = 1_000_000_000;

// ---- tunable parameters (lamports / slots / ratios) ----
const MOM_STAKE = 0.32 * SOL; // max momentum stake; the 1%-of-reserve cap usually binds first
const DIP_STAKE = 0.28 * SOL;
const PROBE_STAKE = 0.012 * SOL; // just above the 0.01 SOL round-trip guardrail
const MIN_MAIN_STAKE = 0.05 * SOL;
const MAX_MAIN_ENTRIES = 70;
const MAX_PROBES = 32;
// Slippage is deliberately asymmetric. Buys are tight (3.5%): a rejected
// order costs nothing and the attempts counter refunds the retry, so
// refusing a fill that already ran away beats chasing it. Sells are wide
// (40%): every exit here is mechanical (stop, trail, time), and a rejected
// exit leaves the position riding a falling curve — landing the sell
// matters far more than squeezing the last few percent of price.
const BUY_SLIPPAGE_BPS = 350;
const SELL_SLIPPAGE_BPS = 4000;
const STOP_LOSS = 0.85; // exit when estimated sell value / cost falls to this
const DIP_STOP_LOSS = 0.85;
const PARTIAL_TP = 1.25; // sell half here
const HARD_TP = 2.3; // sell everything here
const TRAIL_ARM = 1.12; // trailing stop arms once peak ratio reaches this
const TRAIL_GIVEBACK = 0.92; // exit when ratio falls to peak * this
const MAIN_TIME_STOP = 2200; // slots (~20 min) maximum main-lane hold
const MAIN_STALE = 900; // slots after which a non-winning main position is cut
const PROBE_TIME_STOP = 350;
const NO_NEW_BUYS_AFTER = 50000; // elapsed slots; the window is ~54000 slots (6h)
const SELL_ALL_AFTER = 52800;

interface FlowTick {
  slot: number;
  buy: boolean;
  amt: number;
}

interface Coin {
  createdSlot: number;
  creator: string;
  buyers: Set<string>;
  buyerVol: Map<string, number>;
  buyVol: number;
  sellVol: number;
  trades: number;
  peakReal: number;
  creatorSold: number;
  firstPrice: number;
  recent: FlowTick[];
  lastBuy: boolean;
}

interface Held {
  kind: 'mom' | 'dip' | 'probe';
  entrySlot: number;
  peakRatio: number;
  soldHalf: boolean;
  added: boolean;
}

const coins = new Map<string, Coin>();
const held = new Map<string, Held>();
const attempts = new Map<string, number>(); // main-lane buy attempts per mint
const probed = new Set<string>();
const mainTraded = new Set<string>();
const boughtAtLeastGuardrail = new Set<string>();
const roundTripped = new Set<string>();
let firstSlot = -1;
let mainEntries = 0;
let probes = 0;

function priceOf(state: BotState, mint: string): number {
  const c = state.curves.get(mint);
  if (!c || c.virtual_token_reserves === 0n) return 0;
  return Number(c.virtual_quote_reserves) / Number(c.virtual_token_reserves);
}

/** Estimated SOL received for selling the whole position now, fees deducted. */
function estSellValue(state: BotState, mint: string, tokens: bigint): number {
  const c = state.curves.get(mint);
  if (!c) return 0;
  const vt = Number(c.virtual_token_reserves);
  const vq = Number(c.virtual_quote_reserves);
  const tok = Number(tokens);
  // Degenerate curve (empty quote side): no meaningful exit value exists,
  // and letting the formula run would yield a negative estimate that
  // poisons every ratio-based exit check downstream.
  if (vt <= 0 || vq <= 0 || tok <= 0) return 0;
  // Constant-product output, then ~1.25% curve fees.
  return ((vq * tok) / (vt + tok)) * 0.9875;
}

function recentFlow(coin: Coin, slot: number, window: number): { buy: number; sell: number } {
  let buy = 0;
  let sell = 0;
  for (const t of coin.recent) {
    if (slot - t.slot > window) continue;
    if (t.buy) buy += t.amt;
    else sell += t.amt;
  }
  return { buy, sell };
}

function topBuyerShare(coin: Coin): number {
  if (coin.buyVol <= 0) return 1;
  let top = 0;
  for (const v of coin.buyerVol.values()) if (v > top) top = v;
  return top / coin.buyVol;
}

function ingest(state: BotState, batch: Batch): Set<string> {
  const touched = new Set<string>();
  for (const e of batch.events) {
    touched.add(e.mint);
    if (e.event === 'CreateEvent') {
      if (!coins.has(e.mint)) {
        coins.set(e.mint, {
          createdSlot: e.slot,
          creator: e.creator,
          buyers: new Set(),
          buyerVol: new Map(),
          buyVol: 0,
          sellVol: 0,
          trades: 0,
          peakReal: 0,
          creatorSold: 0,
          firstPrice: 0,
          recent: [],
          lastBuy: false,
        });
      }
    } else if (e.event === 'TradeEvent') {
      let coin = coins.get(e.mint);
      if (!coin) {
        // First seen mid-life (sampled universe): age unknown, treat as old
        // so only the dip lane can ever consider it.
        coin = {
          createdSlot: e.slot - 100000,
          creator: e.creator,
          buyers: new Set(),
          buyerVol: new Map(),
          buyVol: 0,
          sellVol: 0,
          trades: 0,
          peakReal: 0,
          creatorSold: 0,
          firstPrice: 0,
          recent: [],
          lastBuy: false,
        };
        coins.set(e.mint, coin);
      }
      const amt = Number(BigInt(e.quote_amount));
      coin.trades += 1;
      coin.lastBuy = e.is_buy;
      const real = Number(BigInt(e.real_quote_reserves));
      if (real > coin.peakReal) coin.peakReal = real;
      if (coin.firstPrice === 0) coin.firstPrice = priceOf(state, e.mint);
      if (e.is_buy) {
        coin.buyVol += amt;
        coin.buyers.add(e.user);
        coin.buyerVol.set(e.user, (coin.buyerVol.get(e.user) ?? 0) + amt);
      } else {
        coin.sellVol += amt;
        if (e.user === coin.creator) coin.creatorSold += amt;
      }
      coin.recent.push({ slot: e.slot, buy: e.is_buy, amt });
      if (coin.recent.length > 400) coin.recent.splice(0, coin.recent.length - 400);
    }
  }
  for (const f of batch.fills) {
    if (f.status === 'filled' && f.side === 'buy' && BigInt(f.quote_lamports) >= 10_000_000n) {
      boughtAtLeastGuardrail.add(f.mint);
      if (BigInt(f.quote_lamports) >= 40_000_000n) mainTraded.add(f.mint);
    }
    if (f.status === 'filled' && f.side === 'sell' && boughtAtLeastGuardrail.has(f.mint)) {
      roundTripped.add(f.mint);
    }
    if (f.status === 'rejected' && f.side === 'buy') {
      // A refused buy cost nothing; allow the signal a couple of retries.
      const n = attempts.get(f.mint) ?? 0;
      if (n > 0) attempts.set(f.mint, n - 1);
    }
  }
  return touched;
}

interface Candidate {
  mint: string;
  kind: 'mom' | 'dip' | 'probe';
  stake: number;
  score: number;
}

function evaluate(state: BotState, mint: string, slot: number): Candidate | null {
  const coin = coins.get(mint);
  const curve = state.curves.get(mint);
  if (!coin || !curve || curve.complete) return null;
  if (state.positions.has(mint) || held.has(mint) || mainTraded.has(mint)) return null;
  const real = Number(curve.real_quote_reserves);
  const cap = Number(state.maxBuyLamports(mint));
  const age = slot - coin.createdSlot;
  const buyShare = coin.buyVol / Math.max(1, coin.buyVol + coin.sellVol);
  const flow = recentFlow(coin, slot, 300);
  const flowShare = flow.buy / Math.max(1, flow.buy + flow.sell);

  // Lane 1: momentum — young, crowded, buy-dominated, still flowing.
  if (
    (attempts.get(mint) ?? 0) < 3 &&
    age >= 20 &&
    age <= 2500 &&
    real >= 18 * SOL &&
    real <= 74 * SOL &&
    coin.buyers.size >= 12 &&
    coin.trades >= 14 &&
    buyShare >= 0.68 &&
    flow.buy >= 3 * SOL &&
    flowShare >= 0.62 &&
    topBuyerShare(coin) <= 0.45 &&
    coin.creatorSold <= 0.2 * coin.buyVol &&
    cap >= MIN_MAIN_STAKE
  ) {
    const stake = Math.min(cap * 0.98, MOM_STAKE);
    const score = coin.buyers.size + flow.buy / SOL + buyShare * 10;
    return { mint, kind: 'mom', stake, score };
  }

  // Lane 2: dip-bounce — was big, fell hard, buyers returning.
  if (
    (attempts.get(mint) ?? 0) < 3 &&
    age <= 9000 &&
    coin.peakReal >= 60 * SOL &&
    real >= 8 * SOL &&
    real <= 0.5 * coin.peakReal &&
    coin.buyers.size >= 12 &&
    flow.buy >= 1.5 * SOL &&
    flowShare >= 0.8 &&
    coin.lastBuy &&
    topBuyerShare(coin) <= 0.5 &&
    cap >= MIN_MAIN_STAKE
  ) {
    const stake = Math.min(cap * 0.98, DIP_STAKE);
    const score = coin.buyers.size + flow.buy / SOL + (1 - real / coin.peakReal) * 10;
    return { mint, kind: 'dip', stake, score };
  }
  return null;
}

function probeCandidate(state: BotState, mint: string, slot: number): Candidate | null {
  const coin = coins.get(mint);
  const curve = state.curves.get(mint);
  if (!coin || !curve || curve.complete) return null;
  if (state.positions.has(mint) || held.has(mint) || probed.has(mint)) return null;
  if (roundTripped.has(mint) || boughtAtLeastGuardrail.has(mint)) return null;
  const real = Number(curve.real_quote_reserves);
  const age = slot - coin.createdSlot;
  const buyShare = coin.buyVol / Math.max(1, coin.buyVol + coin.sellVol);
  if (
    age >= 10 &&
    age <= 6000 &&
    real >= 6 * SOL &&
    coin.buyers.size >= 5 &&
    buyShare >= 0.55 &&
    Number(state.maxBuyLamports(mint)) >= PROBE_STAKE
  ) {
    return { mint, kind: 'probe', stake: PROBE_STAKE, score: coin.buyers.size + buyShare * 10 };
  }
  return null;
}

function onBatch(state: BotState, batch: Batch): OrderInput[] {
  const slot = batch.slot;
  if (firstSlot < 0) firstSlot = slot;
  const elapsed = slot - firstSlot;
  const touched = ingest(state, batch);
  const orders: OrderInput[] = [];
  const maxOrders = state.hello.caps.max_orders_per_batch;
  const tx = Number(state.txFeeLamports());
  let free = Number(state.freeCashLamports());
  const pendingMints = new Set<string>();
  for (const p of state.pending.values()) pendingMints.add(p.order.mint);

  // ---- exits first: freeing a position slot matters more than a new entry ----
  for (const [mint, pos] of state.positions) {
    if (orders.length >= maxOrders) break;
    if (pendingMints.has(mint)) continue;
    const meta = held.get(mint) ?? { kind: 'mom' as const, entrySlot: slot, peakRatio: 1, soldHalf: false, added: false };
    held.set(mint, meta);
    const cost = Number(pos.cost_lamports);
    if (cost <= 0 || pos.token_amount <= 0n) continue;
    const ratio = estSellValue(state, mint, pos.token_amount) / cost;
    if (ratio > meta.peakRatio) meta.peakRatio = ratio;
    const ageHeld = slot - meta.entrySlot;
    const coin = coins.get(mint);
    const flow = coin ? recentFlow(coin, slot, 200) : { buy: 0, sell: 0 };

    // Pyramid once into a confirmed winner: the size cap binds every entry,
    // so a second cap-sized buy is how a running position gets real weight.
    if (meta.kind !== 'probe' && !meta.added && ratio >= 1.15 && ageHeld >= 30 && orders.length < maxOrders) {
      const add = Math.min(Number(state.maxBuyLamports(mint)) * 0.98, 0.3 * SOL);
      if (add >= MIN_MAIN_STAKE && free > add + tx) {
        orders.push({ side: 'buy', mint, quote_lamports: BigInt(Math.floor(add)), max_slippage_bps: BUY_SLIPPAGE_BPS });
        free -= add + tx;
        meta.added = true;
      }
    }
    let sellAll = false;
    let sellHalf = false;
    if (elapsed >= SELL_ALL_AFTER) sellAll = true;
    else if (meta.kind === 'probe') {
      if (ratio >= 1.12 || ratio <= 0.9 || ageHeld >= PROBE_TIME_STOP) sellAll = true;
    } else {
      const sl = meta.kind === 'dip' ? DIP_STOP_LOSS : STOP_LOSS;
      if (ratio <= sl) sellAll = true;
      else if (ratio >= HARD_TP) sellAll = true;
      else if (meta.peakRatio >= TRAIL_ARM && ratio <= meta.peakRatio * TRAIL_GIVEBACK) sellAll = true;
      else if (ageHeld >= MAIN_TIME_STOP) sellAll = true;
      else if (ageHeld >= MAIN_STALE && ratio < 1.05) sellAll = true;
      else if (flow.sell > 3 * SOL && flow.sell > 2.5 * flow.buy && ratio < 1.1) sellAll = true;
      else if (!meta.soldHalf && ratio >= PARTIAL_TP) sellHalf = true;
    }

    if (sellAll) {
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: SELL_SLIPPAGE_BPS });
      free -= tx;
      held.delete(mint);
    } else if (sellHalf) {
      const half = pos.token_amount / 2n;
      if (half > 0n) {
        orders.push({ side: 'sell', mint, token_amount: half, max_slippage_bps: SELL_SLIPPAGE_BPS });
        free -= tx;
        meta.soldHalf = true;
      }
    }
  }

  // ---- entries ----
  if (elapsed < NO_NEW_BUYS_AFTER && orders.length < maxOrders) {
    let slotsFree = state.hello.caps.max_open_positions - state.committedPositionCount();
    let mainSlots = roundTripped.size >= 22 ? slotsFree : Math.max(0, slotsFree - 1);
    // Sells decided this batch do not free a slot until they fill, so entries
    // only use slots that are already free.
    const candidates: Candidate[] = [];
    for (const mint of touched) {
      if (pendingMints.has(mint)) continue;
      const c = evaluate(state, mint, slot);
      if (c) candidates.push(c);
    }
    candidates.sort((a, b) => b.score - a.score || (a.mint < b.mint ? -1 : 1));

    for (const c of candidates) {
      if (orders.length >= maxOrders || mainSlots <= 0) break;
      if (mainEntries >= MAX_MAIN_ENTRIES) break;
      if (free < c.stake + tx) continue;
      orders.push({
        side: 'buy',
        mint: c.mint,
        quote_lamports: BigInt(Math.floor(c.stake)),
        max_slippage_bps: BUY_SLIPPAGE_BPS,
      });
      free -= c.stake + tx;
      slotsFree -= 1;
      mainSlots -= 1;
      mainEntries += 1;
      attempts.set(c.mint, (attempts.get(c.mint) ?? 0) + 1);
      held.set(c.mint, { kind: c.kind, entrySlot: slot, peakRatio: 1, soldHalf: false, added: false });
    }

    // Guardrail pacing: aim for 22 round trips spread over the window; if we
    // are behind pace (counting positions already open), spend one probe.
    const paceTarget = Math.min(24, Math.floor((elapsed / 36000) * 24) + 2);
    const inFlight = roundTripped.size + state.committedPositionCount();
    if (
      slotsFree > 0 &&
      orders.length < maxOrders &&
      probes < MAX_PROBES &&
      inFlight < paceTarget &&
      free > PROBE_STAKE + tx
    ) {
      const probeCands: Candidate[] = [];
      for (const mint of touched) {
        if (pendingMints.has(mint) || held.has(mint)) continue;
        const c = probeCandidate(state, mint, slot);
        if (c) probeCands.push(c);
      }
      probeCands.sort((a, b) => b.score - a.score || (a.mint < b.mint ? -1 : 1));
      const c = probeCands[0];
      if (c) {
        orders.push({
          side: 'buy',
          mint: c.mint,
          quote_lamports: BigInt(Math.floor(c.stake)),
          max_slippage_bps: BUY_SLIPPAGE_BPS,
        });
        probes += 1;
        probed.add(c.mint);
        held.set(c.mint, { kind: 'probe', entrySlot: slot, peakRatio: 1, soldHalf: false, added: false });
      }
    }
  }

  return orders;
}

await runBot({ onBatch });
