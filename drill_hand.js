/* Drill mode "フロップ→リバー": keeps one board and plays the hand to the end.
   The page (drill.html) owns the score, the answer buttons and the result box;
   this file deals hands, runs the solver workers and draws the table. */
window.HandDrill = (() => {
const N = window.NagiHand, $ = id => document.getElementById(id);
const SPOT = { k: "six_btn25_bb_v5", rake: [0.05, 8], turn: [0.75], river: [0.75], raise: [1.0] };
const ST = ["フロップ", "ターン", "リバー"], POS = ["BB", "BTN"];
let SP = null, BUF = null, BW = null, flops = [], packs = {}, spot = null, loading = null;
let H = null, NEXT = null, shown = null, on = false, log = [], seat = "both", keep = true, hooks = null, token = 0;
try { const c = JSON.parse(localStorage.getItem("nagi-drill-hand") || "null"); if (c) { seat = c.seat || seat; keep = c.keep !== false; } } catch (e) {}
const saveCfg = () => { try { localStorage.setItem("nagi-drill-hand", JSON.stringify({ seat, keep })); } catch (e) {} };

// ---------- data
async function gunzip(buf) { return JSON.parse(await new Response(new Blob([buf]).stream().pipeThrough(new DecompressionStream("gzip"))).text()); }
function load() {
  const get = (f, t) => fetch(f).then(r => { if (!r.ok) throw new Error(f + " " + r.status); return r[t](); });
  return loading = loading || Promise.all([get(`sp_${SPOT.k}.json`, "json"), get(`sp_${SPOT.k}.wasm`, "arrayBuffer")]).then(([j, b]) => {
    SP = j; BUF = b; const w = N.boardWeights(j); flops = Object.keys(j.idx); BW = flops.map(f => w[f] || 0);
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
  const cur = H && !H.end && !H.tree.pre ? (H.need ? [{ H }] : N.futures(H)) : [], nx = NEXT ? N.futures(NEXT) : [];
  const want = [...cur.slice(0, 1).map(x => [x.H, 0]), ...cur.slice(1, 2).map(x => [x.H, 1]), ...nx.slice(0, 1).map(x => [x.H, 1])];
  const keys = new Set([...cur, ...nx].map(x => N.lineKey(x.H))); if (H && H.job) keys.add(H.job.key);
  for (const j of [...jobs.values()]) if (!keys.has(j.key) || (j.state === "wait" && !want.some(w => N.lineKey(w[0]) === j.key))) drop(j);
  const j0 = want.map(([K, s]) => job(K, s))[0];
  // the needed street must not queue behind a guess that turned out wrong
  if (H && H.need && j0 && j0.state === "wait" && slots[0] && slots[0].job && slots[0].job !== j0) drop(slots[0].job);
  pump().catch(() => {});
}

// ---------- dealing
async function make(flop) {
  await load(); const f = flop || flops[N.pick(BW, Math.random)], t = await pack(f);
  const hero = seat === "both" ? (Math.random() < 0.5 ? 0 : 1) : seat === "bb" ? 0 : 1;
  // a hand the opponent ends before the player decides anything is no question: deal again
  for (let i = 0; ; i++) { const K = N.auto(N.deal(spot, f, t, hero, Math.random, keep)); if ((!K.end && !K.need) || i > 30) { K.sp = N.PERMS[Math.floor(Math.random() * 24)]; return K; } }
}
const dc = c => N.permCard(c, H.sp), hand = p => N.cardsOf(H.hands[p]).map(dc);

// ---------- drawing
const jp = a => hooks.ajp(a);
function table() {
  const b = N.board(H).map(dc), end = H.end;
  const all = end && end.kind === "showdown" ? [...N.cardsOf(H.flop), ...H.run].map(dc) : b;
  $("board").innerHTML = [0, 1, 2, 3, 4].map(i => all[i] ? hooks.card(all[i], false) : '<div class="card slot"></div>').join("");
  const now = end ? end.pot : H.pot + H.c[0] + H.c[1];
  $("pot").hidden = false; $("pot").textContent = `ポット ${now.toFixed(1)}bb` + (end ? "" : ` · 残り ${(H.stack - Math.max(H.c[0], H.c[1])).toFixed(1)}bb`);
  const by = [0, 1, 2].map(s => H.line.filter(x => x.street === s)).filter(x => x.length);
  $("ctx").innerHTML = by.map(l => `<span class="hl"><b>${ST[l[0].street]}</b>${l.map(x => `<i class="${x.p === H.hero ? "me" : ""}">${POS[x.p]} ${jp(x.a)}</i>`).join("")}</span>`).join("") || `<span class="hl"><b>フロップ</b></span>`;
  $("villain").hidden = false;
  $("villain").innerHTML = `<span class="lbl">${POS[1 - H.hero]}</span>` + (end ? hand(1 - H.hero).map(c => hooks.card(c, false)).join("") : '<div class="card back"></div><div class="card back"></div>');
  $("hand").innerHTML = hand(H.hero).map(c => hooks.card(c, true)).join("");
  $("herolbl").textContent = "あなた · " + POS[H.hero];
}
function ask() {
  const r = N.row(H), ks = N.options(H), pot = H.pot + H.c[0] + H.c[1], own = H.c[H.hero], call = Math.max(...H.c) - own;
  table(); top();
  const pct = a => a.startsWith("Bet") ? `${Math.round(N.amt(a) / pot * 100)}%` : a.startsWith("Raise") ? `${(N.amt(a) / Math.max(...H.c)).toFixed(1)}x` : a === "Call" ? `${call.toFixed(1)}bb` : " ";
  // chips already in on this street are gone, so fold reads as 0
  const q = { kind: "hand", cat: ["hf", "ht", "hr"][H.street], spot: "BTN 2.5 vs BB · " + ST[H.street], board: N.board(H).map(dc), hand: hand(H.hero), pot,
    actions: ks.map(k => r.a[k]), sub: ks.map(k => pct(r.a[k])), strat: ks.map(k => r.strat[k]), ev: ks.map(k => r.ev[k] + own), ks };
  // still on the preliminary solution: show the question now, grade it on the final one
  if (H.tree.pre) { const K = H, j = H.job; q.pending = j.done.then(T => { if (H !== K) return; if (K.tree.pre) N.swap(K, T); K.job = null; const x = N.row(K); q.strat = ks.map(k => x.strat[k]); q.ev = ks.map(k => x.ev[k] + own); q.pending = null; ahead(); }); q.pending.catch(() => {}); }
  hooks.ask(q);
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
async function start(flop) {
  const my = ++token; log = []; hooks.clear(); $("answers").innerHTML = "";
  try {
    let K = !flop && NEXT ? NEXT : null; NEXT = null;
    if (!K) { if (!SP) $("ctx").textContent = "読み込み中…"; K = await make(flop); }
    if (my !== token || !on) return; H = K; shown = null; ask(); ahead();
  } catch (e) { if (my === token && on) fail(e, () => start(flop)); }
}
// called by the page once the answer is graded
function answered(q, i, g, loss) {
  log.push({ street: H.street, a: q.actions[i], g, loss, best: q.actions[q.ev.indexOf(Math.max(...q.ev))] });
  N.act(H, q.ks[i]); N.auto(H);
  if (H.end) finish(); ahead();
  if (!NEXT) { const my = token; make().then(K => { if (my === token && on && !NEXT) { NEXT = K; ahead(); } }).catch(() => {}); }
  return !!H.end;
}
async function next() {
  if (!H || H.end) return start();
  const my = token; hooks.clear();
  if (H.need) {
    const K = H, j = job(H, 0); K.street++; table(); K.street--; wait(j); ahead();
    try { const T = await (j.state === "done" ? j.done : j.first); if (my !== token || !on || H !== K) return; j.onprog = null; H.job = T.pre ? j : null; N.enter(H, T); N.auto(H); }
    catch (e) { if (my === token && on) fail(e, next); return; }
    // the opponent may have closed the street by itself only when the player had nothing to decide
    if (H.end) { table(); finish(); hooks.show(); return; }
    if (H.need) return next();
  }
  ask(); ahead();
}
function finish() {
  table();
  const e = H.end, tot = log.reduce((t, x) => t + x.loss, 0), cols = hooks.cols;
  const out = e.kind === "fold" ? `${POS[e.folder]} フォールド` : e.win > 0 ? "勝ち" : e.win < 0 ? "負け" : "引き分け";
  const md = e.kind === "showdown" ? `${N.MADE[N.made(H, H.hero)[0]]} vs ${N.MADE[N.made(H, 1 - H.hero)[0]]}` : "";
  $("handsum").innerHTML = `<div class="hsum"><b>${out}</b><span class="mute">${md}</span><span class="num">EVロス ${tot.toFixed(2)}bb</span></div>` +
    log.map(x => `<div class="hrow"><i style="background:${cols[x.g]}"></i><span class="mute">${ST[x.street]}</span><span>${jp(x.a)}${x.g > 1 ? ` → <b>${jp(x.best)}</b>` : ""}</span><span class="num">${x.loss < 0.005 ? "0" : "-" + x.loss.toFixed(2)}bb</span></div>`).join("");
  $("handsum").hidden = false; $("sameflop").hidden = false;
}
function draw() { document.querySelectorAll("#hseat button").forEach(b => b.setAttribute("aria-pressed", b.dataset.v === seat)); document.querySelectorAll("#hkeep button").forEach(b => b.setAttribute("aria-pressed", (b.dataset.v === "1") === keep)); }
function init(h) {
  hooks = h; draw();
  document.querySelectorAll("#hseat button").forEach(b => b.onclick = () => { seat = b.dataset.v; saveCfg(); draw(); NEXT = null; start(); });
  document.querySelectorAll("#hkeep button").forEach(b => b.onclick = () => { keep = b.dataset.v === "1"; saveCfg(); draw(); NEXT = null; start(); });
  $("sameflop").onclick = () => start(H.flop);
}
function enter() { on = true; H = null; start(); }
function leave() { on = false; token++; H = null; NEXT = null; for (const j of [...jobs.values()]) drop(j); $("villain").hidden = true; $("herolbl").textContent = "あなたのハンド"; }
// the player answered before the final solution was in
function late(q, then) {
  const j = H.job, my = token; if (j) wait(j, true);
  q.pending.then(() => { if (my !== token || !on) return; const d = $("answers").querySelector(".solve"); if (d) d.remove(); then(); }, e => { if (my === token && on) fail(e, () => start()); });
}
return { init, enter, leave, next, answered, late, get state() { return { H, NEXT, jobs, slots }; } };
})();
