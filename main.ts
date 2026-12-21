// Pump.fun 6H paper sprint bot (agent-fun/replay/v2).
//
// Wire protocol, in one paragraph: the harness writes newline-delimited JSON
// to stdin -- one "hello" line (capital, caps, fees, seed), then one "batch"
// line per slot group (events, marks, fills, account), then a "done" line.
// For every batch this bot writes exactly one reply line to stdout echoing
// the batch seq, carrying the orders decided on that batch. Amounts on the
// wire are u64 decimal strings; internally everything is BigInt lamports or
// plain numbers for ratios. No clock, no randomness, no network: the same
// batch stream always produces the same orders, byte for byte.
//
// Strategy shape (density + pyramiding + written exits):
//   * Only five positions may be open at once, so turnover is the engine:
//     enter liquid momentum early, exit on a written rule, recycle the slot
//     into the next coin. The guardrail bar (a >=0.01 SOL round trip on at
//     least 20 distinct coins, drawdown <= 50%) is treated as a floor to
//     clear early, not a target to creep up on at the end.
//   * Entries need real reserves (the per-batch buy cap is 1% of real quote
//     reserves, so a coin with no real SOL cannot take a meaningful order),
//     recent buy-side dominance, several distinct buyers, and a price that
//     is rising but not yet vertical.
//   * Winners get pyramided: while a position is in profit, near its peak,
//     and flow is still buy-led, add in capped steps up to a per-coin cost
//     ceiling. Losers are never averaged down.
//   * Exits are written down, not discretionary: hard stop, trailing stop
//     once the peak gain is real, a partial take-profit on very large gains,
//     time/stale stops to free slots, and a tail throttle keyed to elapsed
//     slots (the final window is six hours, roughly 54k slots): no fresh
//     entries late, flatten before the end so the closing auction is ours.
//   * Per-coin loss is capped by the stop and the cost ceiling; global
//     stakes halve if estimated equity draws down, protecting the 50%
//     drawdown guardrail and the beat-hold-cash (net PnL > 0) bar.

type Order =
  | { side: "buy"; client_id: string; mint: string; quote_lamports: string; max_slippage_bps: number }
  | { side: "sell"; client_id: string; mint: string; token_amount: string; max_slippage_bps: number };

const SOL = 1_000_000_000n;
const sol = (x: number): bigint => BigInt(Math.round(x * 1e9));

// ---- tunables (final: mature-coin density + build/pyramid adds) --------
// Local dev grading drove these numbers: small-coin probes lost money
// (the 1%-of-real-reserve cap starves them and fees dominate), while
// entering mature coins (real reserves >= 10 SOL, strong buy-led flow,
// many distinct buyers) and then building size over the first adds --
// pyramiding only while the position holds or proves profit -- graded
// positive with compliant coverage (25 round-trip coins, ~3% drawdown).
// Stops at 0.80 and 0.88 both graded worse than 0.84; looser trailing
// stops and more aggressive adds also graded worse, so they stay tight.
const P = {
  // entry gates
  minRealSol: 10.0,         // mature coins: cap (1% of real) can take size
  minTrades: 20,
  minBuyers: 20,
  minAgeSlots: 15,
  maxAgeSlots: 9000,        // do not chase old coins
  flowWindowSlots: 320,     // recent-flow lookback
  minFlowBuySol: 2.5,       // buy SOL inside the flow window
  minBuyShare: 0.65,        // buy share of flow-window SOL
  minMomentum: 1.20,        // price vs flow-window start
  maxMomentum: 3.0,         // above this the move is already vertical
  maxFromFirst: 5.5,        // price vs first seen price
  minPeakFrac: 0.88,        // price must hold >=88% of its peak
  // sizing
  baseStakeSol: 0.5,
  minOrderSol: 0.02,        // comfortably above the 0.01 round-trip floor
  cashReserveSol: 0.25,
  // pyramiding winners
  addMinRatio: 1.25,       // mark/cost needed before adding
  addPeakFrac: 0.95,
  addCooldownSlots: 55,
  maxAdds: 5,
  addStakeSol: 0.42,
  maxCoinCostSol: 1.8,
  // exits
  stopRatio: 0.84,          // hard stop on estimated net sell value / cost
  trailArmRatio: 1.35,      // trailing stop arms once peak gain is real
  trailKeepFrac: 0.86,      // exit if value falls to 86% of peak ratio
  trailArm2Ratio: 2.0,
  trailKeep2Frac: 0.90,
  takeProfitRatio: 2.6,     // sell part of a very large winner
  takeProfitFrac: 0.5,
  timeStopSlots: 6000,      // held this long without much gain -> recycle
  timeStopMaxRatio: 1.15,
  hardHoldSlots: 9000,
  staleSlots: 700,          // no trades for this long and not winning -> out
  staleMaxRatio: 1.06,
  reentryCooldownSlots: 2500,
  // tail throttle (six-hour final window ~54k slots)
  noEntryAfterSlots: 44000,
  tightenAfterSlots: 47500,
  flattenAfterSlots: 51500,
  // coverage floor: distinct round-trip coins
  coverageTarget: 24,       // aim past the 20-coin guardrail
  coverageRelaxAfterSlots: 26000,
  // slippage tolerance (latency is 2 slots; momentum moves fast)
  buySlippageBps: 1200,
  sellSlippageBps: 3200,
  feeBps: 125,              // protocol 95 + creator 30, for mark estimates
};

// ---- per-coin state ------------------------------------------------------
interface TradeMark { slot: number; isBuy: boolean; solAmt: number; price: number }
interface Coin {
  mint: string;
  createdSlot: number;
  trades: number;
  buyers: Set<string>;
  firstPrice: number;
  peakPrice: number;
  price: number;
  realQuote: bigint;
  virtualQuote: bigint;
  virtualToken: bigint;
  complete: boolean;
  lastTradeSlot: number;
  recent: TradeMark[];      // capped ring, oldest first
}
interface PosMeta {
  entrySlot: number;
  adds: number;
  lastBuySlot: number;
  peakRatio: number;
  tookProfit: boolean;
}

const coins = new Map<string, Coin>();
const posMeta = new Map<string, PosMeta>();
const exitedAt = new Map<string, number>();
const boughtMints = new Set<string>();
const pending = new Map<string, Order>(); // client_id -> order in flight

let hello: any = null;
let cash = 0n;
let positions = new Map<string, { tokens: bigint; cost: bigint }>();
let firstSlot = -1;
let orderSeq = 0;

function priceOf(vq: bigint, vt: bigint): number {
  if (vt <= 0n) return 0;
  return Number(vq) / Number(vt);
}

function getCoin(mint: string, slot: number): Coin {
  let c = coins.get(mint);
  if (!c) {
    c = {
      mint, createdSlot: slot, trades: 0, buyers: new Set(), firstPrice: 0,
      peakPrice: 0, price: 0, realQuote: 0n, virtualQuote: 0n,
      virtualToken: 0n, complete: false, lastTradeSlot: slot, recent: [],
    };
    coins.set(mint, c);
  }
  return c;
}

function applyReserves(c: Coin, e: any): void {
  c.virtualToken = BigInt(e.virtual_token_reserves ?? "0");
  c.virtualQuote = BigInt(e.virtual_quote_reserves ?? e.virtual_sol_reserves ?? "0");
  c.realQuote = BigInt(e.real_quote_reserves ?? e.real_sol_reserves ?? "0");
  const p = priceOf(c.virtualQuote, c.virtualToken);
  if (p > 0) {
    c.price = p;
    if (c.firstPrice === 0) c.firstPrice = p;
    if (p > c.peakPrice) c.peakPrice = p;
  }
}

// Estimated net lamports from selling `tokens` into the curve now:
// constant-product out = vq * t / (vt + t), less the trading fee.
function estSellNet(c: Coin, tokens: bigint): bigint {
  if (tokens <= 0n || c.virtualToken <= 0n || c.virtualQuote <= 0n) return 0n;
  const gross = (c.virtualQuote * tokens) / (c.virtualToken + tokens);
  return gross - (gross * BigInt(P.feeBps)) / 10000n;
}

function maxBuy(c: Coin): bigint {
  const bps = BigInt(hello?.caps?.max_order_bps_of_real_reserve ?? 100);
  return (c.realQuote * bps) / 10000n;
}

function txFee(): bigint {
  const f = hello?.fees;
  if (!f) return 105000n;
  return BigInt(f.base_fee_lamports ?? "5000") + BigInt(f.priority_fee_lamports ?? "100000");
}

function freeCash(): bigint {
  let free = cash;
  for (const o of pending.values()) {
    free -= txFee();
    if (o.side === "buy") free -= BigInt(o.quote_lamports);
  }
  return free;
}

function committedCount(): number {
  const mints = new Set<string>(positions.keys());
  for (const o of pending.values()) if (o.side === "buy") mints.add(o.mint);
  return mints.size;
}

function hasPending(mint: string, side: string): boolean {
  for (const o of pending.values()) if (o.mint === mint && o.side === side) return true;
  return false;
}

function flowStats(c: Coin, slot: number): { buySol: number; sellSol: number; startPrice: number; n: number } {
  let buySol = 0, sellSol = 0, startPrice = 0, n = 0;
  for (const t of c.recent) {
    if (slot - t.slot > P.flowWindowSlots) continue;
    if (startPrice === 0) startPrice = t.price;
    if (t.isBuy) buySol += t.solAmt; else sellSol += t.solAmt;
    n++;
  }
  return { buySol, sellSol, startPrice, n };
}

function equityEstimate(): bigint {
  let eq = cash;
  for (const [mint, pos] of positions) {
    const c = coins.get(mint);
    if (c) eq += estSellNet(c, pos.tokens);
  }
  return eq;
}

interface Candidate { coin: Coin; score: number; stakeSol: number }

function entryCandidate(c: Coin, slot: number, relaxed: boolean): Candidate | null {
  if (c.complete || c.price <= 0) return null;
  if (positions.has(c.mint) || hasPending(c.mint, "buy")) return null;
  const lastExit = exitedAt.get(c.mint);
  if (lastExit !== undefined && slot - lastExit < P.reentryCooldownSlots) return null;
  const age = slot - c.createdSlot;
  if (age < P.minAgeSlots || age > P.maxAgeSlots) return null;
  const minReal = relaxed ? 1.6 : P.minRealSol;
  if (c.realQuote < sol(minReal)) return null;
  if (c.trades < (relaxed ? 7 : P.minTrades)) return null;
  if (c.buyers.size < (relaxed ? 5 : P.minBuyers)) return null;
  if (c.firstPrice > 0 && c.price / c.firstPrice > P.maxFromFirst) return null;
  if (c.peakPrice > 0 && c.price < P.minPeakFrac * c.peakPrice) return null;
  const flow = flowStats(c, slot);
  if (flow.n < (relaxed ? 4 : 6)) return null;
  const flowTotal = flow.buySol + flow.sellSol;
  if (flowTotal <= 0) return null;
  const buyShare = flow.buySol / flowTotal;
  if (buyShare < (relaxed ? 0.52 : P.minBuyShare)) return null;
  if (flow.buySol < (relaxed ? 0.55 : P.minFlowBuySol)) return null;
  let momentum = 1;
  if (flow.startPrice > 0) momentum = c.price / flow.startPrice;
  if (momentum < (relaxed ? 1.03 : P.minMomentum)) return null;
  if (momentum > P.maxMomentum) return null;
  const cap = maxBuy(c);
  if (cap < sol(P.minOrderSol)) return null;
  // Score blends flow size, buy dominance and momentum; stake follows it.
  const score =
    Math.log1p(flow.buySol) * 1.4 +
    (buyShare - 0.5) * 3.0 +
    Math.min(momentum - 1, 1.5) * 1.1 +
    Math.min(c.buyers.size, 60) / 60;
  const stakeSol = P.baseStakeSol * Math.max(0.55, Math.min(1.5, 0.55 + score / 3.2));
  return { coin: c, score, stakeSol };
}

function decide(batch: any): Order[] {
  const slot: number = batch.slot;
  if (firstSlot < 0) firstSlot = slot;
  const elapsed = slot - firstSlot;
  const orders: Order[] = [];
  const maxOrders: number = hello?.caps?.max_orders_per_batch ?? 16;
  const maxOpen: number = hello?.caps?.max_open_positions ?? 5;
  const push = (o: Order): boolean => {
    if (orders.length >= maxOrders) return false;
    orders.push(o);
    pending.set(o.client_id, o);
    return true;
  };
  const nextId = (): string => `o${++orderSeq}`;

  // ---- exits and pyramiding on held positions ----
  for (const [mint, pos] of positions) {
    const c = coins.get(mint);
    if (!c || pos.cost <= 0n) continue;
    let meta = posMeta.get(mint);
    if (!meta) {
      meta = { entrySlot: slot, adds: 0, lastBuySlot: slot, peakRatio: 1, tookProfit: false };
      posMeta.set(mint, meta);
    }
    const ratio = Number(estSellNet(c, pos.tokens)) / Number(pos.cost);
    if (ratio > meta.peakRatio) meta.peakRatio = ratio;
    if (hasPending(mint, "sell")) continue;

    const held = slot - meta.entrySlot;
    let sellFrac = 0;
    if (elapsed >= P.flattenAfterSlots) sellFrac = 1;
    else if (ratio <= P.stopRatio) sellFrac = 1;
    else if (meta.peakRatio >= P.trailArm2Ratio && ratio <= meta.peakRatio * P.trailKeep2Frac) sellFrac = 1;
    else if (meta.peakRatio >= P.trailArmRatio && ratio <= meta.peakRatio * P.trailKeepFrac) sellFrac = 1;
    else if (elapsed >= P.tightenAfterSlots && ratio < 1.15) sellFrac = 1;
    else if (held >= P.hardHoldSlots) sellFrac = 1;
    else if (held >= P.timeStopSlots && ratio < P.timeStopMaxRatio) sellFrac = 1;
    else if (slot - c.lastTradeSlot >= P.staleSlots && ratio < P.staleMaxRatio) sellFrac = 1;
    else if (!meta.tookProfit && ratio >= P.takeProfitRatio) sellFrac = P.takeProfitFrac;

    if (sellFrac > 0) {
      const tokens = sellFrac >= 1 ? pos.tokens : (pos.tokens * BigInt(Math.round(sellFrac * 1000))) / 1000n;
      if (tokens > 0n) {
        if (sellFrac >= 1) exitedAt.set(mint, slot);
        else meta.tookProfit = true;
        push({
          side: "sell", client_id: nextId(), mint,
          token_amount: tokens.toString(), max_slippage_bps: P.sellSlippageBps,
        });
      }
      continue;
    }

    // Pyramid a winner: in profit, near peak, flow still buy-led. Early on,
    // the 1%-of-real cap makes the first fill a probe, so a fresh position
    // that is holding its entry (ratio >= 0.98) may also build toward size
    // for its first few adds; after that only proven profit earns adds.
    const building = held < 700 && meta.adds < 3 && ratio >= 0.98;
    if (
      elapsed < P.noEntryAfterSlots &&
      meta.adds < P.maxAdds &&
      slot - meta.lastBuySlot >= P.addCooldownSlots &&
      !hasPending(mint, "buy") &&
      (ratio >= P.addMinRatio || building) &&
      c.peakPrice > 0 && c.price >= P.addPeakFrac * c.peakPrice &&
      pos.cost < sol(P.maxCoinCostSol)
    ) {
      const flow = flowStats(c, slot);
      const flowTotal = flow.buySol + flow.sellSol;
      const buyShare = flowTotal > 0 ? flow.buySol / flowTotal : 0;
      if (buyShare >= 0.54 && flow.buySol >= 0.5) {
        const room = sol(P.maxCoinCostSol) - pos.cost;
        let amount = sol(P.addStakeSol);
        const cap = (maxBuy(c) * 98n) / 100n;
        if (amount > cap) amount = cap;
        if (amount > room) amount = room;
        const spendable = freeCash() - sol(P.cashReserveSol) - txFee();
        if (amount > spendable) amount = spendable;
        if (amount >= sol(P.minOrderSol)) {
          meta.adds++;
          meta.lastBuySlot = slot;
          push({
            side: "buy", client_id: nextId(), mint,
            quote_lamports: amount.toString(), max_slippage_bps: P.buySlippageBps,
          });
        }
      }
    }
  }

  // ---- fresh entries on coins traded in this batch ----
  if (elapsed < P.noEntryAfterSlots) {
    const equity = equityEstimate();
    const capital = BigInt(hello?.capital?.lamports ?? "10000000000");
    // Protect the drawdown guardrail: shrink stakes when equity sags,
    // stop fresh risk (coverage probes aside) if it sags hard.
    const equityFrac = capital > 0n ? Number(equity) / Number(capital) : 1;
    const stakeScale = equityFrac < 0.72 ? 0.45 : equityFrac < 0.88 ? 0.7 : 1;
    const coverageShort = boughtMints.size < P.coverageTarget;
    const relaxed = coverageShort && elapsed >= P.coverageRelaxAfterSlots;
    const riskOff = equityFrac < 0.58 && !relaxed;

    if (!riskOff) {
      const touched = new Set<string>();
      for (const e of batch.events ?? []) if (e.event === "TradeEvent") touched.add(e.mint);
      const candidates: Candidate[] = [];
      for (const mint of touched) {
        const c = coins.get(mint);
        if (!c) continue;
        const cand = entryCandidate(c, slot, relaxed);
        if (cand) candidates.push(cand);
      }
      candidates.sort((a, b) => b.score - a.score || (a.coin.mint < b.coin.mint ? -1 : 1));
      for (const cand of candidates) {
        if (committedCount() >= maxOpen) break;
        if (orders.length >= maxOrders) break;
        let amount = sol(cand.stakeSol * stakeScale);
        const cap = (maxBuy(cand.coin) * 98n) / 100n;
        if (amount > cap) amount = cap;
        const spendable = freeCash() - sol(P.cashReserveSol) - txFee();
        if (amount > spendable) amount = spendable;
        if (amount < sol(P.minOrderSol)) continue;
        boughtMints.add(cand.coin.mint);
        posMeta.set(cand.coin.mint, {
          entrySlot: slot, adds: 0, lastBuySlot: slot, peakRatio: 1, tookProfit: false,
        });
        push({
          side: "buy", client_id: nextId(), mint: cand.coin.mint,
          quote_lamports: amount.toString(), max_slippage_bps: P.buySlippageBps,
        });
      }
    }
  }
  return orders;
}

function applyBatch(batch: any): void {
  for (const f of batch.fills ?? []) pending.delete(f.client_id);
  const account = batch.account;
  if (account) {
    cash = BigInt(account.cash_lamports ?? "0");
    positions = new Map();
    for (const p of account.positions ?? []) {
      const tokens = BigInt(p.token_amount ?? "0");
      if (tokens > 0n) positions.set(p.mint, { tokens, cost: BigInt(p.cost_lamports ?? "0") });
    }
  }
  for (const m of batch.marks ?? []) {
    const c = getCoin(m.mint, m.slot ?? batch.slot);
    applyReserves(c, m);
  }
  for (const e of batch.events ?? []) {
    if (e.event === "CreateEvent") {
      const c = getCoin(e.mint, e.slot ?? batch.slot);
      c.createdSlot = e.slot ?? batch.slot;
      applyReserves(c, e);
      c.realQuote = 0n;
    } else if (e.event === "TradeEvent") {
      const c = getCoin(e.mint, e.slot ?? batch.slot);
      applyReserves(c, e);
      c.trades++;
      c.lastTradeSlot = e.slot ?? batch.slot;
      if (e.is_buy && c.buyers.size < 400) c.buyers.add(e.user);
      const solAmt = Number(BigInt(e.quote_amount ?? e.sol_amount ?? "0")) / 1e9;
      c.recent.push({ slot: e.slot ?? batch.slot, isBuy: !!e.is_buy, solAmt, price: c.price });
      if (c.recent.length > 96) c.recent.splice(0, c.recent.length - 96);
    } else if (e.event === "CompleteEvent") {
      const c = getCoin(e.mint, e.slot ?? batch.slot);
      c.complete = true;
    }
  }
  // Drop meta for positions that are fully closed and not pending a buy.
  for (const mint of [...posMeta.keys()]) {
    if (!positions.has(mint) && !hasPending(mint, "buy")) posMeta.delete(mint);
  }
}

// ---- wire loop -------------------------------------------------------------
let buffer = "";
process.stdin.setEncoding("utf8");
process.stdin.on("data", (chunk: string) => {
  buffer += chunk;
  let idx = buffer.indexOf("\n");
  while (idx >= 0) {
    const line = buffer.slice(0, idx).trim();
    buffer = buffer.slice(idx + 1);
    idx = buffer.indexOf("\n");
    if (!line) continue;
    const msg = JSON.parse(line);
    if (msg.type === "hello") {
      hello = msg;
      cash = BigInt(msg.capital?.lamports ?? "0");
    } else if (msg.type === "batch") {
      applyBatch(msg);
      const orders = decide(msg);
      process.stdout.write(JSON.stringify({ type: "reply", seq: msg.seq, orders }) + "\n");
    } else if (msg.type === "done") {
      // Final account arrives here; nothing to answer.
    }
  }
});
