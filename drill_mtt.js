// Tournament preflop drill: 8-max, 1bb BB ante, no rake, chip EV. Data: six_mtt_<stack>_ev.json (scripts/build_mtt_drill.py)
(function (G) {
"use strict";
const STACKS = [20]; // calibrated depths only
const KINDS = [["all", "すべて"], ["mrfi", "オープン"], ["mvo", "オープンに対して"], ["mvr", "3ベット・オールインに対して"], ["mbl", "SB vs BB"]];
const cache = {}; let stack = STACKS[0], kind = "all", D = null, last = null, cb = null;
try { const s = JSON.parse(localStorage.getItem("nagi-mtt") || "{}"); if (STACKS.includes(s.stack)) stack = s.stack; if (KINDS.some(k => k[0] === s.kind)) kind = s.kind; } catch (e) {}
const $ = id => document.getElementById(id);

function catOf(n, pos) {
  const N = pos.length, live = n.h.filter(x => !x.endsWith(" Fold"));
  const early = n.h.slice(0, N - 2);
  if (n.p >= N - 2 && early.length === N - 2 && early.every(x => x.endsWith(" Fold"))) return "mbl";
  if (!live.length) return "mrfi";
  return / Open /.test(live[0]) && live.slice(1).every(x => x.endsWith(" Call")) ? "mvo" : "mvr";
}
const combos = i => { const r = Math.floor(i / 13), c = i % 13; return r === c ? 6 : r < c ? 4 : 12; };
function pick(ws, rnd) { let t = 0; for (const w of ws) t += w; let r = rnd() * t; for (let i = 0; i < ws.length; i++) { r -= ws[i]; if (r < 0) return i; } return ws.length - 1; }
// how often a hand is asked: obvious decisions are rare, close ones common
function interest(n, h) {
  const k = n.a.length, q = Array.from({ length: k }, (_, a) => n.q[a * 169 + h]).sort((x, y) => y - x), gap = q[0] - q[1];
  const fold = n.a[0] === "Fold" && q[0] === n.q[h];
  return fold ? (gap > 60 ? 0.03 : gap > 25 ? 0.15 : 0.7) : gap > 150 ? 0.25 : gap > 60 ? 0.5 : 1;
}
function load(s) {
  return cache[s] || (cache[s] = fetch(`six_mtt_${s}_ev.json`).then(r => { if (!r.ok) throw r.status; return r.json(); }).then(d => { prep(d); return d; }).catch(e => { delete cache[s]; throw e; }));
}
function prep(d) { d.nodes.forEach(n => { n.cat = catOf(n, d.pos); n.iw = Float64Array.from({ length: 169 }, (_, h) => n.w[h] * combos(h) * interest(n, h)); }); return d; }
/** one question: {n, h}; the kinds are balanced first, then nodes by the square root of how often they come up */
function draw(d, kind, rnd) {
  const kinds = kind === "all" ? KINDS.slice(1).map(k => k[0]).filter(k => d.nodes.some(n => n.cat === k)) : [kind];
  const k = kinds[Math.floor(rnd() * kinds.length)], ns = d.nodes.filter(n => n.cat === k);
  const n = ns[pick(ns.map(x => Math.sqrt(x.r)), rnd)];
  return { n, h: pick(n.iw, rnd) };
}
/** chips in front of every seat, who folded, last action */
function table(d, n) {
  const N = d.pos.length, bet = d.pos.map((_, i) => i === N - 1 ? 1 : i === N - 2 ? 0.5 : 0), out = bet.map(() => false), ai = bet.map(() => false);
  const cap = i => d.stack - (i === N - 1 ? d.ante : 0);
  for (const s of n.h) {
    const [p, a, x] = s.split(" "), i = d.pos.indexOf(p);
    if (a === "Fold") out[i] = true;
    else if (a === "Limp") bet[i] = 1;
    else if (a === "Call") bet[i] = Math.min(Math.max(...bet), cap(i));
    else if (a === "All-in") { bet[i] = cap(i); ai[i] = true; }
    else if (x) bet[i] = +x;
  }
  return { bet, out, ai };
}
function question(d, n, h, hand, cls, ajp) {
  const k = n.a.length, live = n.h.filter(x => !x.endsWith(" Fold"));
  const line = live.length ? live.map(x => { const [p, ...a] = x.split(" "); return p + " " + ajp(a.join(" ")) + (a.length > 1 ? "bb" : ""); }).join(" → ") : n.h.length ? "全員フォールド" : "";
  return { kind: "mtt", cat: n.cat, spot: `トーナメント · ${d.stack}bb · BBアンティ`, board: [], pot: n.pot, text: line, hand, cls: d.classes[h], h, node: n,
    actions: n.a, strat: n.a.map((_, a) => n.s[a * 169 + h] / 100), ev: n.a.map((_, a) => n.q[a * 169 + h] / 100) };
}
function seats(d, q) {
  const t = table(d, q.node), f = x => String(+x.toFixed(1));
  return `<span class="seats s8">${d.pos.map((p, i) => `<i class="${i === q.node.p ? "me" : ""}${t.out[i] ? " out" : ""}"><b>${p}</b><span>${t.out[i] ? "−" : t.ai[i] ? "AI" : t.bet[i] ? f(t.bet[i]) : ""}</span></i>`).join("")}</span>`;
}
function grid(q, acol) {
  const n = q.node;
  return D.classes.map((c, h) => {
    let x = 0; const st = n.a.map((a, i) => { const f = n.s[i * 169 + h]; if (!f) return ""; const s = `${acol(a)} ${x}% ${x + f}%`; x += f; return s; }).filter(Boolean).join(",");
    return `<i class="${n.w[h] < 1 ? "no" : ""}${h === q.h ? " me" : ""}"><u style="height:${n.w[h]}%;background:linear-gradient(90deg,${st})"></u><b>${c}</b></i>`;
  }).join("");
}
function store() { try { localStorage.setItem("nagi-mtt", JSON.stringify({ stack, kind })); } catch (e) {} }
function bar() {
  $("tstack").innerHTML = STACKS.map(s => `<button data-v="${s}" aria-pressed="${s === stack}">${s}bb</button>`).join("");
  $("tkind").innerHTML = KINDS.map(([k, l]) => `<button data-v="${k}" aria-pressed="${k === kind}">${l}</button>`).join("");
  $("tstack").querySelectorAll("button").forEach(b => b.onclick = () => { stack = +b.dataset.v; store(); bar(); cb.next(); });
  $("tkind").querySelectorAll("button").forEach(b => b.onclick = () => { kind = b.dataset.v; store(); bar(); cb.next(); });
}
/** gives a new question to put(q, seatsHtml) */
function next(put) {
  const s = stack, k = kind;
  return load(s).then(d => {
    if (s !== stack || k !== kind) return;
    D = d; let x, key, t = 0; do { x = draw(d, k, Math.random); key = d.nodes.indexOf(x.n) + ":" + x.h; } while (key === last && t++ < 5); last = key;
    const q = question(d, x.n, x.h, cb.hand(x.h), null, cb.ajp); put(q, seats(d, q));
  });
}
const API = { init: c => { cb = c; }, enter: bar, next, answered: q => { $("rgrid").hidden = false; $("rcells").innerHTML = grid(q, cb.acol); }, prep, draw, table, question, catOf, KINDS };
if (typeof module !== "undefined" && module.exports) module.exports = API; else G.MttDrill = API;
})(typeof window !== "undefined" ? window : globalThis);
