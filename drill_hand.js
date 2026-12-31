/* Drill mode "プリフロップ→リバー": one hand from the first preflop decision to the river.
   The page (drill.html) owns the score, the answer buttons and the result box;
   this file deals hands, runs the solver workers and draws the table. */
window.HandDrill = (() => {
const N = window.NagiHand, $ = id => document.getElementById(id);
const SPOT = { k: "six_btn25_bb_v5", rake: [0.05, 8], turn: [0.75], river: [0.75], raise: [1.0], pre: "six_nl25_ev.json" };
const ST = { "-1": "プリフロップ", 0: "フロップ", 1: "ターン", 2: "リバー" }, POS = ["BB", "BTN"];
let SP = null, BUF = null, BW = null, flops = [], packs = {}, spot = null, loading = null;
// the hand is P while it is preflop and H from the flop on
let PRE = null, P = null, H = null, NEXT = null, on = false, replay = false, timer = 0, gridNow = null, from = "pre", autoGo = false, log = [], seat = "both", keep = true, hooks = null, token = 0;
try { const c = JSON.parse(localStorage.getItem("nagi-drill-hand") || "null"); if (c) { seat = c.seat || seat; keep = c.keep !== false; from = c.from || from; autoGo = !!c.autoGo; } } catch (e) {}
const saveCfg = () => { try { localStorage.setItem("nagi-drill-hand", JSON.stringify({ seat, keep, from, autoGo })); } catch (e) {} };

// ---------- data
async function gunzip(buf) { return JSON.parse(await new Response(new Blob([buf]).stream().pipeThrough(new DecompressionStream("gzip"))).text()); }
function load() {
  const get = (f, t) => fetch(f).then(r => { if (!r.ok) throw new Error(f + " " + r.status); return r[t](); });
  return loading = loading || Promise.all([get(`sp_${SPOT.k}.json`, "json"), get(`sp_${SPOT.k}.wasm`, "arrayBuffer"), get(SPOT.pre, "json")]).then(([j, b, p]) => {
    SP = j; PRE = p; BUF = b; const w = N.boardWeights(j); flops = Object.keys(j.idx); BW = flops.map(f => w[f] || 0);
    spot = { ...SPOT, pot: j.pot, stack: j.stack, max_bets: j.max_bets, WL: j.W.map(x => Object.fromEntries(x.map((v, i) => [j.classes[i], v]))) };
  }).catch(e => { loading = null; throw e; });
}
const pack = async f => { if (!packs[f]) { const [o, n] = SP.idx[f]; packs[f] = N.packTree(await gunzip(new Uint8Array(BUF, o, n))); const ks = Object.keys(packs); if (ks.length > 8) delete packs[ks[0]]; } return packs[f]; };

// ---------- solver: slot 0 serves the hand being played, slot 1 works ahead
let MOD = null; const slots = [null, null], jobs = new Map(); let seq = 0;
const SRC = `let X,cur=0;onmessage=async e=>{const m=e.data;try{if(m.mod){const r=await WebAssembly.instantiate(m.mod,{env:{progress:(i,ex)=>postMessage({id:cur,ex}),partial:(p,n)=>postMessage({id:cur,part:new TextDecoder().decode(new Uint8Array(X.memory.buffer,p,n).slice())})}});X=r.exports}cur=m.id;const s=new TextEncoder().encode(JSON.stringify(m.req));const p=X.alloc(s.length);new Uint8Array(X.memory.buffer,p,s.length).set(s);const o=X.solve(p,s.length),n=X.out_len();const out=new TextDecoder().decode(new Uint8Array(X.memory.buffer,o,n).slice());X.dealloc(p,s.length);postMessage({id:m.id,out})}catch(err){postMessage({id:m.id,err:String(err)})}}`;
let url = null;
async function mod() { MOD = MOD || fetch("nagi_solver.wasm", { cache: "no-cache" }).then(r => { if (!r.ok) throw new Error("solver " + r.status); return r.arrayBuffer(); }).then(b => WebAssembly.compile(b)); try { return await MOD; } catch (e) { MOD = null; throw e; } }
function job(K, side) {
  const key = N.lineKey(K); let j = jobs.get(key);
  if (!j) { j = { key, id: ++seq, req: N.nextReq(K), side, state: "wait", ex0: null, ex: null }; j.done = new Promise((a, b) => { j.res = a; j.rej = b; }); j.done.catch(() => {}); j.first = new Promise((a, b) => { j.got = a; j.done.then(a, b); }); j.first.catch(() => {}); jobs.set(key, j); }
  else if (side < j.side) j.side = side;
  return j;
}
async function pump() {
  const m = await mod();
  for (let i = 0; i < 2; i++) {
    if (slots[i] && slots[i].job) continue;
    const j = [...jobs.values()].find(x => x.state === "wait" && x.side === i); if (!j) continue;
    let s = slots[i], first = !s;
    if (first) { url = url || URL.createObjectURL(new Blob([SRC], { type: "text/javascript" })); s = slots[i] = { w: new Worker(url) }; }
    s.job = j; j.state = "run";
    s.w.onerror = () => settle(s, j, null, "worker"); 
    s.w.onmessage = e => { const d = e.data; if (d.id !== j.id) return; if (d.ex != null) { j.ex0 = j.ex0 || d.ex; j.ex = d.ex; if (j.onprog) j.onprog(j); return; } if (d.part != null) { const T = JSON.parse(d.part); T.pre = true; j.got(N.solvedTree(T)); return; } settle(s, j, d.out, d.err); };
    s.w.postMessage({ mod: first ? m : null, id: j.id, req: j.req });
  }
}
function settle(s, j, out, err) {
  if (s.job !== j) return; s.job = null;
  try { if (err) throw new Error(err); const T = JSON.parse(out); if (T.error) throw new Error(T.error); j.state = "done"; j.res(N.solvedTree(T)); }
  catch (e) { jobs.delete(j.key); s.w.terminate(); slots[slots.indexOf(s)] = null; j.rej(e); }
  pump().catch(() => {});
}
function drop(j) { const i = slots.findIndex(s => s && s.job === j); if (i >= 0) { slots[i].w.terminate(); slots[i] = null; } jobs.delete(j.key); }
// start on the streets the player is likely to reach; forget everything else
function ahead() {
  const cur = H && !H.end && !H.tree.pre ? (H.need ? [{ H }] : N.futures(H)) : [], nx = NEXT && !NEXT.pre ? N.futures(NEXT) : [];
  const want = [...cur.slice(0, 1).map(x => [x.H, 0]), ...cur.slice(1, 2).map(x => [x.H, 1]), ...nx.slice(0, 1).map(x => [x.H, 1])];
  const keys = new Set([...cur, ...nx].map(x => N.lineKey(x.H))); if (H && H.job) keys.add(H.job.key);
  for (const j of [...jobs.values()]) if (!keys.has(j.key) || (j.state === "wait" && !want.some(w => N.lineKey(w[0]) === j.key))) drop(j);
  const j0 = want.map(([K, s]) => job(K, s))[0];
  // the needed street must not queue behind a guess that turned out wrong
  if (H && H.need && j0 && j0.state === "wait" && slots[0] && slots[0].job && slots[0].job !== j0) drop(slots[0].job);
  pump().catch(() => {});
}

// ---------- dealing
const rnd = Math.random, one = a => a[Math.floor(rnd() * a.length)];
async function make(flop) {
  await load(); const f = flop || flops[N.pick(BW, rnd)], t = await pack(f), sp = one(N.PERMS);
  if (from === "pre") for (let i = 0; ; i++) {
    const s = seat === "all" ? Math.floor(rnd() * 6) : seat === "both" ? one([3, 5]) : seat === "bb" ? 5 : 3;
    const K = N.autoPre(N.dealPre(PRE, f, s, seat === "all" ? "all" : "duel", rnd, keep));
    if ((!K.end && !K.flopNext && N.fairPre(K)) || i > 200) { K.sp = sp; return K; }
  }
  const hero = seat === "both" ? one([0, 1]) : seat === "bb" ? 0 : 1;
  // a hand the opponent ends before the player decides anything is no question: deal again
  for (let i = 0; ; i++) { const K = N.auto(N.deal(spot, f, t, hero, rnd, keep)); if ((!K.end && !K.need) || i > 30) { K.sp = sp; return K; } }
}
const cur = () => P || H, dc = c => N.permCard(c, cur().sp), show = h => N.cardsOf(h).map(dc);

// ---------- drawing
const jp = a => hooks.ajp(a), pill = (me, t) => `<i class="${me ? "me" : ""}">${t}</i>`;
const five = cs => [0, 1, 2, 3, 4].map(i => cs[i] ? hooks.card(cs[i], false) : '<div class="card slot"></div>').join("");
const small = h => h ? show(h).map(c => hooks.card(c, false)).join("") : '<div class="card back"></div><div class="card back"></div>';
function table() { if (P) tablePre(); else tablePost(); }
function tablePre() {
  const e = P.end, last = {}; P.line.forEach(x => last[x.p] = x.a);
  $("board").innerHTML = five(e && e.run ? e.run.map(dc) : []);
  $("pot").hidden = false; $("pot").textContent = `ポット ${(e ? e.pot : N.potPre(P)).toFixed(1)}bb`;
  $("ctx").innerHTML = `<span class="seats">${PRE.pos.map((n, i) => `<i class="${i === P.seat ? "me" : ""}${P.out[i] ? " out" : ""}"><b>${n}</b><span>${P.out[i] ? "−" : P.bets[i] ? P.bets[i].toFixed(1).replace(".0", "") : ""}</span></i>`).join("")}</span>`;
  $("villain").hidden = !(e && e.show); if (e && e.show) $("villain").innerHTML = `<span class="lbl">${PRE.pos[P.vs]}</span>` + small(e.show);
  $("hand").innerHTML = show(P.hand).map(c => hooks.card(c, true)).join("");
  $("herolbl").textContent = "あなた · " + PRE.pos[P.seat];
}
function tablePost() {
  const end = H.end;
  $("board").innerHTML = five((end && end.kind === "showdown" ? [...N.cardsOf(H.flop), ...H.run] : N.board(H)).map(dc));
  const now = end ? end.pot : H.pot + H.c[0] + H.c[1];
  $("pot").hidden = false; $("pot").textContent = `ポット ${now.toFixed(1)}bb` + (end ? "" : ` · 残り ${(H.stack - Math.max(H.c[0], H.c[1])).toFixed(1)}bb`);
  const by = [0, 1, 2].map(s => H.line.filter(x => x.street === s)).filter(x => x.length), grp = (t, x) => `<span class="hl"><b>${t}</b>${x}</span>`;
  $("ctx").innerHTML = (H.pline ? grp("プリフロップ", H.pline.map(x => pill(x.me, x.t)).join("")) : "") +
    by.map(l => grp(ST[l[0].street], l.map(x => pill(x.p === H.hero, `${POS[x.p]} ${jp(x.a)}`)).join(""))).join("") || grp("フロップ", "");
  $("villain").hidden = false;
  $("villain").innerHTML = `<span class="lbl">${POS[1 - H.hero]}</span>` + small(end && H.hands[1 - H.hero]);
  $("hand").innerHTML = show(H.hands[H.hero]).map(c => hooks.card(c, true)).join("");
  $("herolbl").textContent = "あなた · " + POS[H.hero];
}
// chips already in on this street are gone, so fold reads as 0
const rows = (r, ks, own) => ({ strat: ks.map(k => r.strat[k]), ev: ks.map(k => r.ev[k] + own) });
function ask() {
  table(); top();
  const pre = !!P, r = pre ? N.prow(P) : N.row(H), ks = pre ? N.optionsPre(P) : N.options(H), c = pre ? P.bets : H.c, own = c[pre ? P.seat : H.hero], most = Math.max(...c);
  const pot = pre ? N.potPre(P) : H.pot + c[0] + c[1];
  const sub = a => a.startsWith("Bet") ? `${Math.round(N.amt(a) / pot * 100)}%` : a.startsWith("Raise") ? `${(N.amt(a) / most).toFixed(1)}x` : a === "Call" ? `${(most - own).toFixed(1)}bb` : " ";
  const q = { kind: "hand", cat: pre ? "hp" : ["hf", "ht", "hr"][H.street], spot: pre ? "6max · " + ST[-1] : "BTN 2.5 vs BB · " + ST[H.street], board: pre ? [] : N.board(H).map(dc), hand: show(pre ? P.hand : H.hands[H.hero]), pot, replay,
    actions: ks.map(k => r.a[k]), sub: ks.map(k => sub(r.a[k])), ks, ...rows(r, ks, own) };
  // still on the preliminary solution: show the question now, grade it on the final one
  if (!pre && H.tree.pre) { const K = H, j = H.job; q.pending = j.done.then(T => { if (H !== K) return; if (K.tree.pre) N.swap(K, T); K.job = null; Object.assign(q, rows(N.row(K), ks, own)); q.pending = null; ahead(); }); q.pending.catch(() => {}); }
  hooks.ask(q);
}
// 13x13 view of the spot just answered
function drawGrid() {
  const d = $("rgrid"); d.hidden = !gridNow; if (!gridNow || !d.open) return;
  const g = gridNow, na = g.a.length, mx = Math.max(...g.w, 1e-9);
  $("rcells").innerHTML = N.CLS.map((c, i) => { const w = g.w[i] / mx; let x = 0; const st = [];
    if (w > 0.005) for (let a = na - 1; a >= 0; a--) { const y = x + g.s[a * 169 + i] * 100; if (y > x) st.push(`${hooks.acol(g.a[a])} ${x.toFixed(1)}% ${y.toFixed(1)}%`); x = y; }
    return `<i class="${i === g.me ? "me" : ""}${w > 0.005 ? "" : " no"}">${st.length ? `<u style="height:${Math.max(8, w * 100).toFixed(0)}%;background:linear-gradient(90deg,${st.join(",")})"></u>` : ""}<b>${c}</b></i>`; }).join("");
}
function wait(j, keepButtons) {
  if (!keepButtons) $("answers").innerHTML = ""; const d = document.createElement("div"); d.className = "solve" + (keepButtons ? " thin" : ""); d.innerHTML = "<i></i><span>計算中</span>"; $("answers").append(d); const bar = d.querySelector("i");
  const draw = x => { const t = x.req.target, p = x.ex ? Math.log(Math.max(x.ex0, 1.01 * t) / Math.max(x.ex, t)) / Math.log(Math.max(x.ex0, 1.01 * t) / t) : 0; bar.style.width = Math.max(4, Math.min(100, p * 100)) + "%"; };
  draw(j); j.onprog = draw;
}
function fail(e, retry) { $("answers").innerHTML = ""; const b = document.createElement("button"); b.className = "again"; b.textContent = "⚠ もう一度"; b.onclick = retry; $("answers").append(b); console.error(e); }

// keep board, hand and buttons on one phone screen
function top() { if (innerWidth <= 700) requestAnimationFrame(() => document.querySelector(".table").scrollIntoView({ block: "start", behavior: "instant" })); }

// ---------- flow
const over = () => !!(P ? P.end : H && H.end);
function clean() { clearTimeout(timer); hooks.clear(); gridNow = null; $("rgrid").hidden = true; }
async function start(flop) {
  const my = ++token; clean(); log = []; replay = false; $("answers").innerHTML = "";
  try {
    let K = !flop && NEXT ? NEXT : null; NEXT = null;
    if (!K) { if (!SP) $("ctx").textContent = "読み込み中…"; K = await make(flop); }
    if (my !== token || !on) return; P = K.pre ? K : null; H = K.pre ? null : K; ask(); ahead();
  } catch (e) { if (my === token && on) fail(e, () => start(flop)); }
}
// called by the page once the answer is graded
function answered(q, i, g, loss) {
  log.push({ street: P ? -1 : H.street, a: q.actions[i], g, loss, best: q.actions[q.ev.indexOf(Math.max(...q.ev))], snap: P ? N.clonePre(P) : N.clone(H) });
  gridNow = P ? N.gridPre(P) : N.grid(H); drawGrid();
  if (P) { N.actPre(P, q.ks[i]); N.autoPre(P); if (P.flopNext && !N.inFlopRange(P, spot, P.seat === 3 ? 1 : 0)) P.end = { kind: "off", pot: N.potPre(P) }; if (P.end) endPre(); }
  else { N.act(H, q.ks[i]); N.auto(H); }
  const end = over(), my = token;
  if (end) finish(); else if (!P) ahead();
  if (!NEXT) make().then(K => { if (my === token && on && !NEXT) { NEXT = K; ahead(); } }).catch(() => {}); else ahead();
  if (autoGo && !$("rgrid").open && (end ? log.every(x => x.g <= 1) : g <= 1)) timer = setTimeout(() => { if (my === token && on) next(); }, end ? 2200 : 900);
  return end;
}
// all-in before the flop: turn the cards over
function endPre() {
  const e = P.end; if (e.kind !== "allin") return;
  const h = N.reveal(P, P.vs, N.cardsOf(P.flop)), used = new Set(N.cardsOf(P.flop + P.hand + (h || ""))), left = [];
  if (!h) return; for (const r of N.RANKS) for (const s of N.SUITS) if (!used.has(r + s)) left.push(r + s);
  e.run = N.cardsOf(P.flop); while (e.run.length < 5) e.run.push(left.splice(Math.floor(rnd() * left.length), 1)[0]);
  const x = N.strength([...e.run, ...N.cardsOf(P.hand)]), y = N.strength([...e.run, ...N.cardsOf(h)]);
  e.show = h; e.win = N.cmpS(x, y); e.md = `${N.MADE[x[0]]} vs ${N.MADE[y[0]]}`;
}
async function next() {
  if (!cur() || over()) return start();
  const my = token; clean();
  if (P) {                                               // the call closed the betting: deal the flop
    if (!P.flopNext) return ask();
    const p = P;
    try { const t = await pack(p.flop); if (my !== token || !on || P !== p) return;
      const K = N.deal(spot, p.flop, t, p.seat === 3 ? 1 : 0, rnd, keep, p.hand); K.sp = p.sp; K.pline = p.line.filter(x => x.a !== "Fold").map(x => ({ me: x.p === p.seat, t: `${PRE.pos[x.p]} ${jp(x.a)}` }));
      P = null; H = N.auto(K);
    } catch (e) { if (my === token && on) fail(e, next); return; }
  }
  if (H.need) {
    const K = H, j = job(H, 0); K.street++; table(); K.street--; wait(j); ahead();
    try { const T = await (j.state === "done" ? j.done : j.first); if (my !== token || !on || H !== K) return; j.onprog = null; H.job = T.pre ? j : null; N.enter(H, T); N.auto(H); }
    catch (e) { if (my === token && on) fail(e, next); return; }
    // the opponent may have closed the street by itself only when the player had nothing to decide
    if (H.end) { finish(); hooks.show(); return; }
    if (H.need) return next();
  }
  ask(); ahead();
}
// play again from one of the decisions of this hand; the cards to come stay the same
function back(i) {
  const s = log[i].snap; token++; clean(); log = log.slice(0, i); replay = true;
  P = s.pre ? N.clonePre(s) : null; H = s.pre ? null : N.clone(s); ask(); ahead();
}
function finish() {
  table();
  const e = cur().end, pos = P ? PRE.pos : POS, me = P ? P.seat : H.hero, tot = log.reduce((t, x) => t + x.loss, 0), cols = hooks.cols;
  const out = e.kind === "fold" ? (e.folder === me ? "フォールド" : P ? "全員フォールド" : `${pos[e.folder]} フォールド`) : e.kind === "stop" ? "プリフロップ終了" : e.kind === "off" ? "レンジ外の手" : e.win > 0 ? "勝ち" : e.win < 0 ? "負け" : "引き分け";
  const md = e.md || (e.kind === "showdown" ? `${N.MADE[N.made(H, H.hero)[0]]} vs ${N.MADE[N.made(H, 1 - H.hero)[0]]}` : "");
  $("handsum").innerHTML = `<div class="hsum"><b>${out}</b><span class="mute">${md}</span><span class="num">EVロス ${tot.toFixed(2)}bb</span></div>` +
    log.map((x, i) => `<button class="hrow" data-i="${i}" aria-label="ここからやり直す"><i style="background:${cols[x.g]}"></i><span class="mute">${ST[x.street]}</span><span>${jp(x.a)}${x.g > 1 ? ` → <b>${jp(x.best)}</b>` : ""}</span><span class="num">${x.loss < 0.005 ? "0" : "-" + x.loss.toFixed(2)}bb</span><span class="re">↺</span></button>`).join("");
  $("handsum").querySelectorAll(".hrow").forEach(b => b.onclick = () => back(+b.dataset.i));
  $("handsum").hidden = false; $("sameflop").hidden = !(H || (e && e.run));
}
const SEG = { hfrom: () => from, hseat: () => seat, hkeep: () => keep ? "1" : "0", hauto: () => autoGo ? "1" : "" };
function draw() { for (const k in SEG) document.querySelectorAll(`#${k} button`).forEach(b => b.setAttribute("aria-pressed", b.dataset.v === SEG[k]())); document.querySelector('#hseat [data-v="all"]').hidden = from !== "pre"; }
function init(h) {
  hooks = h; draw();
  const set = (id, f, deal) => document.querySelectorAll(`#${id} button`).forEach(b => b.onclick = () => { f(b.dataset.v); saveCfg(); draw(); if (deal) { NEXT = null; start(); } });
  set("hfrom", v => { from = v; if (v !== "pre" && seat === "all") seat = "both"; }, true); set("hseat", v => seat = v, true); set("hkeep", v => keep = v === "1", true);
  set("hauto", () => { autoGo = !autoGo; if (!autoGo) clearTimeout(timer); }, false);
  $("rgrid").addEventListener("toggle", () => { if (!on) return; if ($("rgrid").open) clearTimeout(timer); drawGrid(); });
  $("sameflop").onclick = () => start(cur().flop);
}
function enter() { on = true; P = H = null; start(); }
function leave() { on = false; token++; clean(); P = H = null; NEXT = null; for (const j of [...jobs.values()]) drop(j); $("villain").hidden = true; $("herolbl").textContent = "あなたのハンド"; }
// the player answered before the final solution was in
function late(q, then) {
  const j = H.job, my = token; if (j) wait(j, true);
  q.pending.then(() => { if (my !== token || !on) return; const d = $("answers").querySelector(".solve"); if (d) d.remove(); then(); }, e => { if (my === token && on) fail(e, () => start()); });
}
return { init, enter, leave, next, answered, late, get state() { return { P, H, NEXT, jobs, slots, log }; } };
})();
