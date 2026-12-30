/* One board, flop to river: game state for the drill. No DOM here so it can be tested in node.
   Flop strategies come from the precomputed spot pack (exactly solved boards only);
   turn and river are solved on the fly from the ranges that actually reach them. */
(function (G) {
const RANKS = "AKQJT98765432", SUITS = "shdc", RK = "23456789TJQKA", SU = "cdhs";
const cid = c => RK.indexOf(c[0]) * 4 + SU.indexOf(c[1]);
const comboIx = (a, b) => { let x = cid(a), y = cid(b); if (x < y) [x, y] = [y, x]; return x * (x - 1) / 2 + y; };
const cardsOf = s => s.match(/../g) || [];
const ALLC = []; for (const r of RANKS) for (const s of SUITS) ALLC.push(r + s);
const PERMS = (() => { const o = []; for (const a of SUITS) for (const b of SUITS) for (const c of SUITS) for (const d of SUITS) if (new Set([a, b, c, d]).size === 4) o.push({ s: a, h: b, d: c, c: d }); return o; })();
const permCard = (c, p) => c[0] + p[c[1]];
function label(a, b) { const i = RANKS.indexOf(a[0]), j = RANKS.indexOf(b[0]); if (i === j) return a[0] + b[0]; const hi = i < j ? a : b, lo = i < j ? b : a; return hi[0] + lo[0] + (a[1] === b[1] ? "s" : "o"); }
const b64 = s => { const b = atob(s), u = new Uint8Array(b.length); for (let i = 0; i < b.length; i++) u[i] = b.charCodeAt(i); return u; };
const amt = a => parseFloat(a.split(" ")[1]);
const isBet = a => a.startsWith("Bet") || a.startsWith("Raise") || a.startsWith("All-in");
function pick(w, rnd) { let t = 0; for (const x of w) t += x; let r = rnd() * t; for (let i = 0; i < w.length; i++) { r -= w[i]; if (w[i] > 0 && r <= 0) return i; } let k = w.length - 1; while (k > 0 && !(w[k] > 0)) k--; return k; }

// how often each solved board stands for a real flop (its whole group of similar boards)
const isoCount = f => { const cs = cardsOf(f); return new Set(PERMS.map(p => cs.map(c => permCard(c, p)).sort().join(""))).size; };
function boardWeights(sp) { const w = {}; for (const f in sp.map) w[sp.map[f]] = (w[sp.map[f]] || 0) + isoCount(f); return w; }

// pack JSON -> per-hand rows, same shape as the solver's `rows` reply
function packTree(d) {
  return { expl: +d.expl, hands: d.hands.map(h => typeof h === "string" ? h.split(" ") : h),
    nodes: d.nodes.map(n => { const s = b64(n.st), e = b64(n.ev); return { p: n.p, a: n.a, ch: n.ch, s: Float32Array.from(s, x => x / 255), e: Float32Array.from(new Int16Array(e.buffer), x => x / 100) }; }) };
}
function solvedTree(T) { T.nodes.forEach(n => { n.s = Float32Array.from(n.s, x => x / 1000); n.e = Float32Array.from(n.e, x => x / 1000); }); return T; }

// every random choice comes from (hand seed, line so far), so a line worked out ahead of time
// plays out exactly the same way when the player really gets there
function rngOf(str) { let h = 2166136261; for (let i = 0; i < str.length; i++) h = Math.imul(h ^ str.charCodeAt(i), 16777619); return () => { h = (h + 0x6D2B79F5) | 0; let t = Math.imul(h ^ (h >>> 15), 1 | h); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }

const FLOOR = 0.02, DEAD = 0.005, NOISE = 0.02;
// spot: {pot, stack, rake:[rate,cap], turn:[..], river:[..], raise:[..], max_bets, WL:[{label:weight}]x2}
let UID = 0;
function deal(spot, flop, tree, hero, rnd, keep) {
  const W = tree.hands.map((hs, p) => Float32Array.from(hs, h => spot.WL[p][label(h.slice(0, 2), h.slice(2))] || 0));
  const hh = pick(W[hero], rnd), mine = tree.hands[hero][hh], bad = new Set(cardsOf(mine));
  const vil = 1 - hero, vw = W[vil].map((w, i) => bad.has(tree.hands[vil][i].slice(0, 2)) || bad.has(tree.hands[vil][i].slice(2)) ? 0 : w);
  const theirs = tree.hands[vil][pick(vw, rnd)];
  const hands = []; hands[hero] = mine; hands[vil] = theirs;
  const used = new Set([...cardsOf(flop), ...cardsOf(mine), ...cardsOf(theirs)]);
  const left = ALLC.filter(c => !used.has(c)), run = [];
  while (run.length < 2) run.push(left.splice(Math.floor(rnd() * left.length), 1)[0]);
  // 1326-long ranges so they survive the change of hand lists from street to street
  const range = [0, 1].map(p => { const r = new Float32Array(1326); tree.hands[p].forEach((h, i) => { r[comboIx(h.slice(0, 2), h.slice(2))] = W[p][i]; }); return r; });
  return { uid: ++UID, seed: String(rnd()), keep: !!keep, spot, flop, hero, hands, run, prior: range.map(r => r.slice()), range, tree, id: 0, street: 0, pot: spot.pot, stack: spot.stack, c: [0, 0], line: [], end: null };
}
const board = H => [...cardsOf(H.flop), ...H.run.slice(0, H.street)];
const node = H => H.tree.nodes[H.id];
const handIx = (H, p) => { const h = H.hands[p], hs = H.tree.hands[p]; let i = hs.indexOf(h); if (i < 0) i = hs.indexOf(h.slice(2) + h.slice(0, 2)); return i; };
// strategy and EV of the acting player's real hand
function row(H) {
  const n = node(H), L = H.tree.hands[n.p].length, h = handIx(H, n.p);
  if (h < 0) throw new Error("hand missing from the tree: " + H.hands[n.p]);
  return { p: n.p, a: n.a, strat: n.a.map((_, k) => n.s[k * L + h]), ev: n.a.map((_, k) => n.e[k * L + h]) };
}
// take action k: narrows the range, moves chips, and either steps to the next node,
// ends the hand (H.end) or closes the street (H.need = true -> solve the next street)
function act(H, k) {
  const n = node(H), p = n.p, L = H.tree.hands[p].length, a = n.a[k], R = H.range[p], next = new Float32Array(1326);
  let before = 0, after = 0;
  H.tree.hands[p].forEach((h, i) => { const j = comboIx(h.slice(0, 2), h.slice(2)); before += R[j]; next[j] = R[j] * n.s[k * L + i]; after += next[j]; });
  // a line the solution never takes carries no information: keep the range as it was
  if (after < DEAD * before) H.tree.hands[p].forEach(h => { const j = comboIx(h.slice(0, 2), h.slice(2)); next[j] = R[j]; });
  // the hand actually held must stay in the next street's solve even after an off-line play
  const me = comboIx(H.hands[p].slice(0, 2), H.hands[p].slice(2)); if (p === H.hero) next[me] = Math.max(next[me], FLOOR * H.prior[p][me]);
  H.range[p] = next;
  H.line.push({ street: H.street, p, a });
  if (a === "Call") H.c[p] = H.c[1 - p]; else if (isBet(a)) H.c[p] = amt(a);
  const ch = n.ch[k];
  if (ch >= 0) { H.id = ch; return H; }
  if (a === "Fold") { const back = Math.abs(H.c[0] - H.c[1]); H.end = { kind: "fold", folder: p, pot: H.pot + H.c[0] + H.c[1] - back }; return H; }
  H.pot += H.c[0] + H.c[1]; H.stack -= H.c[0]; H.c = [0, 0];
  if (H.street === 2 || H.stack < 0.05) { H.street = 2; H.end = { kind: "showdown", pot: H.pot, win: compare(H) }; } else H.need = true;
  return H;
}
function nextReq(H) {
  const s = H.spot, turn = H.street === 0, b = [...cardsOf(H.flop), ...H.run.slice(0, H.street + 1)], dead = new Set(b);
  const ranges = H.range.map(r => { const o = Array.from(r, x => x < 1e-6 ? 0 : +x.toFixed(6)); return o; });
  const bets = turn ? s.turn : s.river;
  return { board: b.join(""), ranges, iters: turn ? 500 : 1000, target: turn ? 0.3 : 0.2, rows: true, depth: 0,
    // first usable strategy, so the question can appear while the solve goes on. The BB opens the
    // street, so it needs no opponent move yet; the BTN needs a sensible one
    partial: turn ? (H.hero === 0 ? 1000 : 3) : 0,
    cfg: { pot: H.pot, stack: H.stack, bet_sizes: [bets, bets], raise_sizes: [s.raise, s.raise], max_bets: s.max_bets, allin_threshold: 0.67, add_allin: true, street_bets: turn ? [[s.river, s.river]] : [], rake: s.rake[0], rake_cap: s.rake[1], node_sizes: [] } };
}
function enter(H, tree) { H.tree = tree; H.id = 0; H.street++; H.need = false; H.start = { range: H.range.slice(), line: H.line.length }; return H; }
// replace a preliminary solution of this street by the final one: replay the same actions on it
function swap(H, tree) {
  const done = H.line.splice(H.start.line);
  H.tree = tree; H.id = 0; H.range = H.start.range.slice(); H.c = [0, 0];
  for (const x of done) act(H, node(H).a.indexOf(x.a));
  return H;
}
const clone = H => ({ ...H, hands: H.hands.slice(), range: H.range.slice(), c: H.c.slice(), line: H.line.slice() });

const lineKey = H => H.uid + "|" + H.line.map(x => x.street + "" + x.p + x.a).join(",");
// the opponent's move. With H.keep it never folds before the river: its hand is redrawn from
// the part of its range that continues, which is exactly the range the next street is played against
function villain(H) {
  const rnd = rngOf(H.seed + "|" + H.line.map(x => x.a).join(",")), n = node(H), v = 1 - H.hero;
  const f = n.a.indexOf("Fold");
  if (H.keep && f >= 0 && H.street < 2) {
    const hs = H.tree.hands[v], L = hs.length, used = new Set([...cardsOf(H.hands[H.hero]), ...H.run]);
    const w = hs.map((h, i) => used.has(h.slice(0, 2)) || used.has(h.slice(2)) ? 0 : H.range[v][comboIx(h.slice(0, 2), h.slice(2))] * n.a.reduce((t, _, k) => t + (k !== f && n.s[k * L + i] >= NOISE ? n.s[k * L + i] : 0), 0));
    if (w.some(x => x > 0)) { H.hands[v] = hs[pick(w, rnd)]; const s = row(H).strat.map((x, k) => k === f || x < NOISE ? 0 : x); return act(H, pick(s, rnd)); }
  }
  return act(H, pick(row(H).strat.map(x => x < NOISE ? 0 : x), rnd));
}
// overall frequency of each action at the current node
function freq(H) { const n = node(H), L = H.tree.hands[n.p].length, o = new Array(n.a.length).fill(0); let t = 0; H.tree.hands[n.p].forEach((h, i) => { const r = H.range[n.p][comboIx(h.slice(0, 2), h.slice(2))]; t += r; for (let k = 0; k < o.length; k++) o[k] += r * n.s[k * L + i]; }); return o.map(x => t ? x / t : 0); }
// play the opponent (and the BB's automatic flop check) until the player has a real choice
function auto(H) {
  while (!H.end && !H.need) {
    if (node(H).p !== H.hero) { villain(H); continue; }
    if (H.street === 0 && !H.line.length) { const k = node(H).a.indexOf("Check"); if (k >= 0 && freq(H)[k] > 0.97 && row(H).strat[k] > 0.97) { act(H, k); continue; } }
    break;
  }
  return H;
}
// options worth offering: a huge open shove that the solution never makes is left out
const options = H => { const n = node(H), f = freq(H), p = H.pot + H.c[0] + H.c[1]; return n.a.map((a, k) => k).filter(k => !(n.a[k].startsWith("All-in") && f[k] < 0.001 && amt(n.a[k]) > 3 * p)); };
// solves the player may need next, most likely first
function futures(H) {
  const out = [], go = (h, pr) => { if (h.end) return; if (h.need) { out.push({ pr, H: h }); return; } const s = row(h).strat; for (const k of options(h)) { const c = clone(h); act(c, k); auto(c); go(c, pr * (s[k] + 0.01)); } };
  go(H, 1); return out.sort((a, b) => b.pr - a.pr);
}

// ---- showdown
function strength(cs) {
  const r = cs.map(c => RK.indexOf(c[0])), cnt = new Array(13).fill(0); r.forEach(x => cnt[x]++);
  const straight = has => { for (let h = 12; h >= 3; h--) { let ok = true; for (let i = 0; i < 5; i++) if (!has[h - i < 0 ? 12 : h - i]) { ok = false; break; } if (ok) return h; } return -1; };
  const top = (n, skip = []) => { const o = []; for (let x = 12; x >= 0 && o.length < n; x--) if (cnt[x] && !skip.includes(x)) o.push(x); return o; };
  let fl = null; for (const s of SUITS) { const f = cs.filter(c => c[1] === s).map(c => RK.indexOf(c[0])).sort((a, b) => b - a); if (f.length >= 5) fl = f; }
  if (fl) { const has = new Array(13).fill(false); fl.forEach(x => has[x] = true); const h = straight(has); if (h >= 0) return [8, h]; }
  const of = n => { const o = []; for (let x = 12; x >= 0; x--) if (cnt[x] >= n) o.push(x); return o; };
  const q = of(4), t = of(3), p2 = of(2);
  if (q.length) return [7, q[0], ...top(1, [q[0]])];
  if (t.length) { const p = p2.filter(x => x !== t[0]); if (p.length) return [6, t[0], p[0]]; }
  if (fl) return [5, ...fl.slice(0, 5)];
  const st = straight(cnt.map(x => x > 0)); if (st >= 0) return [4, st];
  if (t.length) return [3, t[0], ...top(2, [t[0]])];
  if (p2.length >= 2) return [2, p2[0], p2[1], ...top(1, p2.slice(0, 2))];
  if (p2.length) return [1, p2[0], ...top(3, [p2[0]])];
  return [0, ...top(5)];
}
const MADE = ["ハイカード", "ワンペア", "ツーペア", "スリーカード", "ストレート", "フラッシュ", "フルハウス", "フォーカード", "ストレートフラッシュ"];
const cmpS = (x, y) => { for (let i = 0; i < Math.max(x.length, y.length); i++) { const d = (x[i] || 0) - (y[i] || 0); if (d) return Math.sign(d); } return 0; };
const made = (H, p) => strength([...cardsOf(H.flop), ...H.run, ...cardsOf(H.hands[p])]);
// +1 hero wins, 0 split, -1 villain wins
const compare = H => cmpS(made(H, H.hero), made(H, 1 - H.hero));

// ---- grading: EV given up as a share of the pot in play; 0 perfect, 1 good, 2 close, 3 miss
function grade(loss, freq, pot) { const x = loss / pot; return x < 0.001 || freq >= 0.5 ? 0 : x < 0.01 ? 1 : x < 0.045 ? 2 : 3; }

G.NagiHand = { RANKS, SUITS, cardsOf, PERMS, permCard, label, comboIx, boardWeights, packTree, solvedTree, deal, board, node, row, act, nextReq, enter, swap, lineKey, villain, auto, freq, options, futures, rngOf, clone, strength, cmpS, made, MADE, grade, pick, amt, isBet };
})(typeof window !== "undefined" ? window : globalThis);
