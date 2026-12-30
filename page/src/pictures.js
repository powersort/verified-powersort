/* =====================================================================================
   The five pictures of the page (see stage.js for the shared vocabulary).
   ===================================================================================== */
const ST = { runs: [5, 3, 3, 14, 1, 2], m: null };
const say = (id, html) => { const el = $(id); if (el.innerHTML !== html) el.innerHTML = html; };
const hot = x => '<span class="hot">' + x + "</span>";
const b_ = x => "<b>" + x + "</b>";
/* ends of the runs in pixels, gliding when the run lengths change */
function runEnds(m, G, g, dur) {
  const e = []; for (let i = 0; i <= m.r; i++) e.push(G.F(g.to("b" + i, i === m.r ? 1 : m.s[i] / m.n, { from: 1, dur })));
  return e;
}
const middle = (e, i) => (e[i] + e[i + 1]) / 2;
const mergesUp = m => m.nodes.filter(v => !v.leaf).sort((a, b) => b.P - a.P || a.s - b.s);     /* from the bottom up */

/* dragging the handles between the runs: works in every picture that has the runs on the ground */
function dragRuns(f, F) {
  const sv = f.svg, at = e => { const r = sv.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
  const handle = (x, y) => { const G = F.G, m = ST.m; if (!G || y < G.yR - 9 || y > G.yR + G.hR + 9) return -1;
    let best = -1, d = 12; for (let i = 1; i < m.r; i++) { const q = Math.abs(x - G.X(m.s[i])); if (q < d) { d = q; best = i; } } return best; };
  sv.addEventListener("pointerdown", e => { const [x, y] = at(e), i = handle(x, y); if (i < 0) return; F.drag = i; F.moved = false; if (F.stop) F.stop(); sv.setPointerCapture(e.pointerId); e.preventDefault(); f.paint(); });
  sv.addEventListener("pointermove", e => {
    const [x, y] = at(e);
    if (F.drag > 0) {
      const { s, Ls, r } = ST.m, i = F.drag, k = clamp(Math.round((x - F.G.padL) / F.G.u), s[i - 1] + 1, s[i] + Ls[i] - 1);
      if (k !== s[i]) { const runs = Ls.slice(); runs[i - 1] = k - s[i - 1]; runs[i] = s[i] + Ls[i] - k; F.moved = true; setRuns(runs, "custom", true); }
      return;
    }
    const i = handle(x, y); sv.style.cursor = i > 0 ? "ew-resize" : F.point && F.point(x, y) ? "pointer" : "default";
  });
  const end = e => { if (F.drag > 0) { F.drag = -1; try { sv.releasePointerCapture(e.pointerId); } catch (_) {} f.paint(); if (F.dropped) F.dropped(); } };
  sv.addEventListener("pointerup", end); sv.addEventListener("pointercancel", end);
  sv.addEventListener("pointerleave", () => { if (F.leave) F.leave(); });
}

/* ---------------------------------------------------------------- 1: slabs and boxes */
const F1 = { G: null, m: null, old: null, hot: null, drag: -1, t0: 0, tm: -1e9, intro: false, shaking: 0, tried: 0 };
const fig1 = new Fig("f1svg", (W, g) => {
  const m = F1.m || ST.m, { n, Ls, s, r, P, nodes, depth, lg, M, nH } = m;
  const R = Math.log2(n) + 2, rowH = clamp(248 / R, 17, 36), G = geometry(W, { n, rows: R, rowH, y0: 24, air: 25 });
  G.yR = G.ground; G.hR = 28; F1.G = G;
  const ends = runEnds(m, G, g, F1.drag > 0 ? 70 : 450), sh = rowH - 7, quick = { dur: F1.drag > 0 ? 200 : 450 };
  const order = mergesUp(m), stepT = clamp(1900 / Math.max(1, order.length), 60, 300), tS = 250 + order.length * stepT, tB = tS + 350;
  const t = F1.intro ? g.now - F1.t0 : 1e9; if (F1.intro) { if (t > tB + 900) F1.intro = false; g.busy = true; }
  /* a new random input: the old slabs fade, the runs move, the new slabs grow */
  const tm = g.now - F1.tm, fresh = tm < 900; if (fresh) g.busy = true;
  const roll = smooth((t - tB) / 800), hr = F1.hot && F1.hot.run != null ? F1.hot.run : -1, hs = F1.hot && F1.hot.slab != null ? F1.hot.slab : -1;
  let back = levelLines(G), mid = "", over = "";
  back += line(G.padL, G.y0, W - G.padR, G.y0, { stroke: C.ink, sw: 1.5, op: 0.35 });
  Ls.forEach((L, i) => {
    const x = ends[i], w = ends[i + 1] - x, blue = g.to("lg" + i, lg[i], quick);
    if (roll > 0) back += box(x, w, G.y0, Math.min(blue, (blue + 2) * roll), (blue + 2) * roll, rowH, { op: hr >= 0 && hr !== i ? 0.35 : 1 });
    if (roll > 0.98) {
      const y = G.y0 + (blue + 2) * rowH + 15, txt = fmt(lg[i] + 2, 1);
      if (w >= 128) over += T(x + w / 2, y, "lg(" + n + "/" + L + ") + 2 = " + txt, { size: 12, fill: C.lime });
      else if (w >= 27) over += T(x + w / 2, y, txt, { size: 12, fill: C.lime });
    }
  });
  if (fresh && F1.old && tm < 200) { const q = F1.old, z = q.s.map(a => G.X(a)).concat([G.X(n)]); mergesUp(q).forEach(v => { mid += slab(G.X(v.s), G.X(v.e), G.top(v.P) + 3.5, sh, z, { op: 1 - tm / 200 }); }); }
  order.forEach((v, k) => {
    const e = fresh ? smooth((tm - 360 - k * 30) / 240) : smooth((t - 250 - k * stepT) / 380); if (e <= 0) return;
    if (fresh) g.forget("m" + v.b);
    const id = "m" + v.b, seam = ends[v.b], X0 = G.F(g.to(id + "a", v.s / n, quick)), X1 = G.F(g.to(id + "z", v.e / n, quick)), lv = g.to(id + "p", v.P, quick);
    const x0 = seam + (X0 - seam) * e, x1 = seam + (X1 - seam) * e, y = G.top(lv) + 3.5, dim = hs >= 0 && hs !== v.b || hr >= 0 && (hr < v.lo || hr > v.hi);
    const out = m.Ls.some((L, i) => i >= v.lo && i <= v.hi && v.P > lg[i] + 2 + 1e-9);
    mid += slab(x0, x1, y, sh, ends, { op: (dim ? 0.3 : 1) * Math.min(1, 2 * e), part: i => hr < 0 ? 0.93 : i === hr ? 1 : 0.28, stroke: out ? C.red : hs === v.b ? C.yellow : null, sw: hs === v.b || out ? 2.4 : null });
    const c = String(v.e - v.s), pw = c.length * 7.6 + 11, px = clamp(seam, x0 + pw / 2 + 2, x1 - pw / 2 - 2);
    if (e > 0.9 && x1 - x0 > pw + 5 && !dim && hr < 0) over += rect(px - pw / 2, y + sh / 2 - 8.5, pw, 17, { rx: 8.5, fill: C.dark, op: 0.88 }) + T(px, y + sh / 2 + 4.4, c, { size: 12.5, weight: 700 });
  });
  const yP = G.yR + G.hR;
  mid += runBlocks(G, G.yR, G.hR, ends, Ls, { handles: r > 1, on: F1.drag, op: i => hr >= 0 && hr !== i ? 0.45 : 1 });
  Ls.forEach((L, i) => { const w = ends[i + 1] - ends[i], txt = w >= 44 ? L + " × " + depth[i] : w >= 17 ? "×" + depth[i] : ""; if (txt && t > tS) over += T(middle(ends, i), yP + 17, txt, { size: 12, fill: hr === i ? C.yellow : C.muted }); });
  if (t > tS) over += T(4, yP + 17, "pays", { anchor: "start", size: 11, fill: C.muted });
  /* the meter: all slabs in one bar; its right end is the guarantee */
  const yM = yP + 48, hM = 16, lim = nH + 2 * n, sc = (W - G.padL - G.padR) / g.to("lim", lim, quick), xH = G.padL + g.to("nH", nH, quick) * sc, xE = W - G.padR;
  const paid = Ls.map((_, i) => order.reduce((a, v, k) => a + (i >= v.lo && i <= v.hi ? smooth((t - 250 - k * stepT) / 380) : 0), 0));
  let x = G.padL; back += rect(G.padL, yM, xE - G.padL, hM, { rx: 3, fill: C.greenFill }) + rect(G.padL, yM, xH - G.padL, hM, { rx: 3, fill: C.dark }) + rect(G.padL, yM, xH - G.padL, hM, { rx: 3, fill: C.blueFill });
  Ls.forEach((L, i) => { const w = g.to("pay" + i, L * depth[i], quick) * sc * (depth[i] ? paid[i] / depth[i] : 0); mid += rect(x, yM + 2.5, Math.max(0, w - 0.8), hM - 5, { fill: col(i), op: hr >= 0 && hr !== i ? 0.3 : 1 }); x += w; });
  over += line(xH, yM - 4, xH, yM + hM + 5, { stroke: C.cyan, sw: 2, dash: "3 2.5" }) + line(xE, yM - 6, xE, yM + hM + 6, { stroke: C.lime, sw: 3.4, cap: "round" });
  const small = W < 520, a = small ? "nH" : "n·H = " + fmt(nH, 1), z = small ? "n(H+2)" : "n(H + 2) = " + fmt(lim, 1), wa = a.length * 7.4, wz = z.length * 7.4;
  over += T(clamp(xH, G.padL + wa / 2, xE - wz - 14 - wa / 2), yM + hM + 20, a, { size: 12, fill: C.cyan }) + T(xE, yM + hM + 20, z, { anchor: "end", size: 12, fill: C.lime });
  if (t > 400) over += T(clamp(x, G.padL + 26, xE - 26), yM - 9, "M = " + (t > tS + 400 ? M : Math.round(Ls.reduce((q, L, i) => q + L * paid[i], 0))), { size: 13, weight: 700 });
  over += T(4, yM + hM - 3.5, "cost", { anchor: "start", size: 11, fill: C.muted });
  return { h: yM + hM + 28, html: back + mid + over };
}, () => {
  const m = F1.m || ST.m, { n, Ls, depth, lg, nodes, M, nH, P } = m;
  const bad = m.leafId.filter((_, i) => m.anc[i].some(id => nodes[id].P > lg[i] + 2 + 1e-9)).length;
  let h;
  if (bad) h = hot(plural(bad, "slab") + " outside its box: please report this input!");
  else if (F1.shaking) h = "Shaking: " + b_(F1.tried) + " random inputs so far, " + b_("no") + " slab outside its box.";
  else if (F1.hot && F1.hot.run != null) { const i = F1.hot.run; h = "Run of length " + b_(Ls[i]) + ": " + b_(plural(depth[i], "slab")) + ", so it pays " + Ls[i] + " × " + depth[i] + " = " + b_(Ls[i] * depth[i]) + ". Its box is lg(" + n + "/" + Ls[i] + ") + 2 = " + b_(fmt(lg[i] + 2, 1)) + " levels deep."; }
  else if (F1.hot && F1.hot.slab != null) { const v = nodes.find(q => !q.leaf && q.b === F1.hot.slab); h = v ? "This merge joins " + b_(m.s[v.b] - v.s) + " and " + b_(v.e - m.s[v.b]) + " elements. Its cost: " + b_(v.e - v.s) + "." : ""; }
  else if (m.r < 2) h = "A single run is already sorted: no merges, no cost.";
  else h = F1.tried ? b_(F1.tried) + " random inputs, and never a slab outside its box. Drag the white handles to try your own." :
    "Drag the white handles between the runs, or " + b_("shake") + " them. Whatever you try, no slab sticks out of its box.";
  say("f1cap", h);
  say("g1live", "Here: " + b_(ST.m.M) + " &nbsp;≤&nbsp; " + ST.m.n + " × (" + fmt(ST.m.nH / ST.m.n) + " + 2) = " + b_(fmt(ST.m.nH + 2 * ST.m.n, 1)));
});
F1.point = (x, y) => {
  const G = F1.G, m = F1.m || ST.m, k = (x - G.padL) / G.u; let h = null;
  if (k >= 0 && k < m.n) {
    if (y >= G.yR - 2) h = y <= G.yR + G.hR + 22 ? { run: m.s.findIndex((a, i) => k >= a && k < a + m.Ls[i]) } : null;
    else { const p = Math.floor((y - G.y0) / G.rowH) + 1, v = m.nodes.find(q => !q.leaf && q.P === p && k >= q.s && k < q.e); h = v ? { slab: v.b } : null; }
  }
  if (JSON.stringify(h) !== JSON.stringify(F1.hot)) { F1.hot = h; if (!F1.intro) fig1.paint(); }
  return h;
};
F1.leave = () => { if (F1.hot) { F1.hot = null; fig1.paint(); } };
F1.stop = () => { F1.intro = false; if (F1.shaking) { clearInterval(F1.shaking); F1.shaking = 0; F1.old = F1.m; F1.m = null; F1.tm = performance.now(); } };
/* random run lengths: r positive numbers with sum n */
function randomRuns(n, r) {
  const w = Array.from({ length: r }, () => Math.exp(3.2 * (Math.random() + Math.random() - 1))), W = w.reduce((a, b) => a + b, 0), L = w.map(x => 1 + Math.floor(x / W * (n - r)));
  let rest = n - L.reduce((a, b) => a + b, 0); while (rest-- > 0) L[Math.floor(Math.random() * r)]++;
  return L;
}
function shake() {
  F1.stop(); if (ST.m.r < 2) return; let k = 0;
  const go = () => { if (++k > 12) { F1.stop(); fig1.paint(); return; } F1.tried++; F1.old = F1.m || ST.m; F1.m = psModel(randomRuns(ST.m.n, ST.m.r)); F1.tm = performance.now(); fig1.paint(); };
  F1.shaking = setInterval(go, REDUCED ? 900 : 1050); go();
}

/* ---------------------------------------------------------------- 2: poles and rods */
const F2 = { G: null, st: 2, hb: -1, drag: -1, timer: 0 };
const fig2 = new Fig("f2svg", (W, g) => {
  const m = ST.m, { n, Ls, s, r, P } = m, rows = m.stackBound, rowH = clamp(236 / rows, 19, 42), G = geometry(W, { n, rows, rowH, y0: 46, air: 10 });
  G.yR = G.ground + 4; G.hR = 28; F2.G = G;
  const ends = runEnds(m, G, g, F2.drag > 0 ? 70 : 450), quick = { dur: F2.drag > 0 ? 180 : 450 }, st = F2.st, sh = rowH - 8, hb = F2.hb;
  const order = mergesUp(m), dR = clamp(1500 / Math.max(1, r - 1), 70, 420), dS = clamp(1500 / Math.max(1, r - 1), 70, 380);
  const at = b => { const gap = n / 2 ** P[b]; return (Math.floor((s[b - 1] + Ls[b - 1] / 2) / gap + 1e-9) + 1) * gap; };     /* the pole that catches rod b */
  const caught = new Map(); for (let b = 1; b < r; b++) caught.set(P[b] + ":" + Math.round(at(b) / n * 2 ** 24), b);
  const lit = [];
  let back = levelLines(G, { lit: p => hb > 0 && P[hb] === p }), mid = "", over = "";
  for (let b = 1; b < r; b++) lit[b] = st < 1 ? 0 : g.to("lit" + b, 1, { from: 0, dur: 220, wait: (b - 1) * dR + 380 });
  back += poles(G, Math.min(rows, 10), (p, pos) => {
    const b = caught.get(p + ":" + Math.round(pos / n * 2 ** 24)), l = b ? lit[b] : 0, y = b && b === hb && st > 0;
    return { c: y ? C.yellow : C.cyan, w: poleWidth(p) + (y ? 1.5 : 0), op: y ? 1 : st === 0 ? 0.75 : 0.26 + 0.6 * l * (st === 2 ? 0.75 : 1) };
  }, p => g.to("pole" + p, 1, { from: 0, dur: 520, wait: (p - 1) * 260, ease: "out" }));
  back += line(G.padL, G.ground, W - G.padR, G.ground, { stroke: C.cyan, sw: 1.6, op: 0.6 });
  order.forEach((v, k) => {
    if (st < 2) return;
    const e = g.to("sl" + v.b, 1, { from: 0, dur: 460, wait: k * dS }); if (e <= 0) return;
    const id = "m" + v.b, xa = middle(ends, v.b - 1), xb = middle(ends, v.b), X0 = G.F(g.to(id + "a", v.s / n, quick)), X1 = G.F(g.to(id + "z", v.e / n, quick)), lv = g.to(id + "p", v.P, quick);
    mid += slab(xa + (X0 - xa) * e, xb + (X1 - xb) * e, G.mid(lv) - sh / 2, sh, ends, { op: Math.min(1, 1.6 * e) * (hb > 0 && hb !== v.b ? 0.35 : 0.92), stroke: hb === v.b ? C.yellow : null, sw: hb === v.b ? 2.4 : null });
    over += `<circle cx="${f1(G.X(at(v.b)))}" cy="${f1(G.mid(lv))}" r="4.6" fill="${C.dark}" stroke="${hb === v.b ? C.yellow : C.ink}" stroke-width="1.8" opacity="${op(e * (hb > 0 && hb !== v.b ? 0.3 : 1))}"/>`;
  });
  for (let b = 1; b < r; b++) {
    if (st < 1) break;
    const wait = (b - 1) * dR, y = g.to("ry" + b, G.mid(P[b]), F2.fresh ? { from: 20, dur: 780, wait, ease: "bounce" } : quick), o = g.to("ro" + b, 1, { from: 0, dur: 160, wait: Math.max(0, wait - 60) });
    const fade = st === 2 ? 1 - g.to("sl" + b, 1, {}) : 1, xa = middle(ends, b - 1), xb = middle(ends, b), h = hb === b;
    if (h) back += rect(xa, 12, xb - xa, G.yR - 12, { fill: "rgba(255,255,0,.10)" }) + line(xa, 12, xa, G.yR, { stroke: C.yellow, sw: 1.3, dash: "3 4" }) + line(xb, 12, xb, G.yR, { stroke: C.yellow, sw: 1.3, dash: "3 4" });
    if (o * Math.max(fade, h ? 1 : 0) > 0.02) over += rod(xa, xb, y, h ? C.yellow : C.lime, { op: o * Math.max(fade, h ? 1 : 0), sw: h ? 2.8 : 2.3, hh: Math.min(8, rowH * 0.3) });
  }
  mid += runBlocks(G, G.yR, G.hR, ends, Ls, { handles: r > 1, on: F2.drag });
  Ls.forEach((L, i) => { if (st > 0) over += `<circle cx="${f1(middle(ends, i))}" cy="${f1(G.yR)}" r="3.3" fill="${C.ink}" stroke="${C.dark}" stroke-width="1.2"/>`; });
  return { h: G.yR + G.hR + 10, html: back + mid + over };
}, () => {
  const { Ls, P, r } = ST.m, b = F2.hb;
  document.querySelectorAll("#f2seg button").forEach(q => q.classList.toggle("on", +q.dataset.t === F2.st));
  say("f2cap", b > 0 && b < r && F2.st > 0 ? "The rod from the middle of the " + b_(Ls[b - 1]) + " to the middle of the " + b_(Ls[b]) + " lands on level " + hot(P[b]) + ": this boundary has power " + hot(P[b]) + "." :
    r < 2 ? "A single run has no neighbor, so there is no rod and no merge." :
    ["The poles are a perfectly balanced tree. The merges will follow it as closely as the runs allow.",
     "Every rod lands on the tallest pole in its way.",
     "Merge from the bottom up, each merge on the level of its rod. This gives the slabs of the first picture."][F2.st]);
});
function f2go(st, fresh) {
  if (fresh || st < F2.st || F2.st === 0) { F2.fresh = true; if (st <= 1 || F2.st < 1) fig2.g.forget("ry", "ro", "lit"); fig2.g.forget("sl"); } else F2.fresh = false;
  if (st === 0) fig2.g.forget("pole");
  F2.st = st; F2.hb = -1; fig2.paint();
}
function f2play() {
  clearTimeout(F2.timer); f2go(0, true); const r = ST.m.r, d = clamp(1500 / Math.max(1, r - 1), 70, 420);
  F2.timer = setTimeout(() => { f2go(1, true); F2.timer = setTimeout(() => f2go(2), (r - 1) * d + 1500); }, 1900);
}
F2.stop = () => { clearTimeout(F2.timer); F2.timer = 0; F2.fresh = false; if (F2.st === 0) F2.st = 1; };
F2.point = (x, y) => {
  const G = F2.G, m = ST.m, k = (x - G.padL) / G.u; let hb = -1;
  if (F2.st > 0 && y < G.yR + G.hR + 6) {
    if (F2.st === 2 && y < G.ground) { const p = Math.floor((y - G.y0) / G.rowH) + 1, v = m.nodes.find(q => !q.leaf && q.P === p && k >= q.s && k < q.e); hb = v ? v.b : -1; }
    if (hb < 0) for (let b = 1; b < m.r; b++) if (k > m.s[b - 1] + m.Ls[b - 1] / 2 && k <= m.s[b] + m.Ls[b] / 2) hb = b;
  }
  if (hb !== F2.hb) { F2.hb = hb; fig2.paint(); } return hb > 0;
};
F2.leave = () => { if (F2.hb > 0) { F2.hb = -1; fig2.paint(); } };

/* ---------------------------------------------------------------- 3a: line of sight */
const FA = { p: 3, k: 1, timer: 0, G: null };
const TOUR = [[2, 1], [3, 3], [4, 5], [3, 1], [4, 11], [5, 13], [3, 5], [4, 1], [5, 23]];
const figA = new Fig("f3asvg", (W, g) => {
  const n = 32, G = geometry(W, { n, rows: 5, rowH: 38, y0: 18, air: 12, padL: 12, padR: 12 }); FA.G = G;
  const { p, k } = FA, gap = n / 2 ** p, xl = k * gap, xr = (k + 2) * gap, xm = (k + 1) * gap, pm = poleLevel(xm, n), e = g.to("sight", FA.tick || 0, { dur: 520, from: (FA.tick || 0) - 1 }), t = 1 - Math.abs((FA.tick || 0) - e);
  let h = "";
  for (let q = 1; q <= 5; q++) h += line(G.padL, G.mid(q), W - G.padR, G.mid(q), { stroke: C.cyan, op: 0.13, dash: "2 5" });
  h += poles(G, 5, (q, pos) => q === p && (pos === xl || pos === xr) ? { c: C.lime, w: poleWidth(q) + 1.6, op: 1 } : pos === xm ? { c: C.yellow, w: poleWidth(q) + 1.6, op: 1 } : { c: C.cyan, w: poleWidth(q), op: 0.3 });
  h += line(G.padL, G.ground, W - G.padR, G.ground, { stroke: C.cyan, sw: 1.6, op: 0.6 });
  const y = G.mid(p), a = G.X(xl), z = G.X(xr), c = G.X(xm);
  h += line(a, y, a + (c - a) * t, y, { stroke: C.lime, sw: 2, dash: "5 4" }) + line(z, y, z + (c - z) * t, y, { stroke: C.lime, sw: 2, dash: "5 4" });
  if (t > 0.96) h += `<circle cx="${f1(c)}" cy="${f1(y)}" r="5" fill="${C.yellow}" stroke="${C.dark}" stroke-width="1.6"/>`;
  h += T(a, y - 9, p, { size: 13, weight: 700, fill: C.lime, halo: true }) + T(z, y - 9, p, { size: 13, weight: 700, fill: C.lime, halo: true }) + T(c, G.mid(pm) - 9, pm, { size: 13, weight: 700, fill: C.yellow, halo: true });
  return { h: G.ground + 10, html: h };
});
function sight(p, k) { if (p === FA.p && k === FA.k) return; FA.p = p; FA.k = k; FA.tick = (FA.tick || 0) + 1; figA.paint(); }
function figAinit() {
  let j = 0, left = 2 * TOUR.length, seen = false;                       /* two rounds, and only while it is in view */
  const stop = () => { clearInterval(FA.timer); FA.timer = 0; };
  const run = () => { stop(); if (REDUCED || !seen || left <= 0) return; FA.timer = setInterval(() => { j = (j + 1) % TOUR.length; sight(...TOUR[j]); if (--left <= 0) stop(); }, 1700); };
  watch(figA.svg, on => { seen = on; if (on) run(); else stop(); });
  const point = e => {
    stop(); left = 0;
    const r = figA.svg.getBoundingClientRect(), G = FA.G, x = (e.clientX - r.left - G.padL) / G.u, p = clamp(Math.floor((e.clientY - r.top - G.y0) / G.rowH) + 1, 2, 5), gap = 32 / 2 ** p;
    sight(p, clamp(2 * Math.floor((x / gap - 1) / 2) + 1, 1, 2 ** p - 3));
  };
  figA.svg.addEventListener("pointermove", point); figA.svg.addEventListener("pointerdown", point);
}

/* ---------------------------------------------------------------- 3b: a run climbs */
const FB = { i: -1, k: 0, timer: 0, left: 0, G: null };
const figB = new Fig("f3bsvg", (W, g) => {
  const m = ST.m, { n, Ls, r, nodes, anc } = m, rows = m.stackBound, G = geometry(W, { n, rows, rowH: 190 / rows, y0: 18, air: 10 }), i = clamp(FB.i, 0, r - 1), up = anc[i], k = clamp(FB.k, 0, up.length);
  G.yR = G.ground; G.hR = 26; FB.G = G;
  const ends = runEnds(m, G, g, 450), sh = Math.min(30, G.rowH - 7), seen = new Set(up.slice(0, k).map(id => nodes[id].P)), x = ends[i], w = ends[i + 1] - x;
  let h = levelLines(G, { lit: p => seen.has(p), name: false }), over = "";
  mergesUp(m).forEach(v => { const j = up.findIndex(id => nodes[id] === v), on = j >= 0 && j < k, now = on && j === k - 1;
    h += slab(G.X(v.s), G.X(v.e), G.mid(v.P) - sh / 2, sh, ends, { op: on ? 1 : 0.22, part: q => q === i ? 1 : 0.2, stroke: now ? C.yellow : on ? C.ink : null, sw: now ? 2 : 1.1 }); });
  h += runBlocks(G, G.yR, G.hR, ends, Ls, { op: q => q === i ? 1 : 0.3 });
  const yT = g.to("climb", k ? G.mid(nodes[up[k - 1]].P) : G.yR + G.hR / 2, { dur: 420, ease: "out" });
  h += line(x + w / 2, G.yR, x + w / 2, yT, { stroke: C.yellow, sw: 2, dash: "1 5", cap: "round" });
  for (let j = 0; j < k; j++) over += `<circle cx="${f1(x + w / 2)}" cy="${f1(G.mid(nodes[up[j]].P))}" r="9" fill="${C.dark}" stroke="${C.yellow}" stroke-width="1.6"/>` + T(x + w / 2, G.mid(nodes[up[j]].P) + 4.4, j + 1, { size: 12.5, weight: 700, fill: C.yellow });
  over += rect(x - 1.5, yT - (k ? sh : G.hR) / 2 - 1.5, w + 3, (k ? sh : G.hR) + 3, { rx: 5, stroke: C.yellow, sw: 2.6 });
  return { h: G.yR + G.hR + 10, html: h + over };
}, () => {
  const { Ls, r, nodes, anc } = ST.m, i = clamp(FB.i, 0, r - 1), lv = anc[i].map(id => nodes[id].P), k = clamp(FB.k, 0, lv.length);
  say("f3bcap", !lv.length ? "The only run: it is never merged." : "Run of length " + b_(Ls[i]) + ": " + (k ? "level " + hot(lv.slice(0, k).join(" → ")) : "on the ground") + (k === lv.length ? ". " + b_(plural(k, "merge")) + ", starting on level " + b_(lv[0]) + "." : " …"));
  document.querySelectorAll("#f3chips button").forEach((q, j) => q.classList.toggle("on", j === i));
});
function climb(i, more) {      /* let run i climb, then the next `more` runs */
  clearTimeout(FB.timer); FB.i = i; FB.k = 0; FB.left = more || 0; if (REDUCED) FB.k = 99; figB.paint(); if (REDUCED) return;
  const next = () => { const d = ST.m.anc[clamp(FB.i, 0, ST.m.r - 1)].length;
    if (FB.k < d) { FB.k++; figB.paint(); FB.timer = setTimeout(next, 640); } else if (FB.left > 0) FB.timer = setTimeout(() => climb((FB.i + 1) % ST.m.r, FB.left - 1), 1900); };
  FB.timer = setTimeout(next, 620);
}
function chips() {
  $("f3chips").innerHTML = ST.m.Ls.map((L, i) => '<button style="--c:' + col(i) + '" title="Follow this run">' + L + "</button>").join("");
  document.querySelectorAll("#f3chips button").forEach((q, i) => q.onclick = () => climb(i));
}

/* ---------------------------------------------------------------- 4: can half a run slip through? */
const F4 = { n: 64, L: 14, x: 0.3, extra: 2, raf: 0, trail: [], last: -1, drag: null, G: null, t: 0 };
const CELLS = 400;
function half(a, b) {      /* tallest pole in (a, b]; the two ends of the input count as poles of level 0 */
  for (let p = 0; p < 12; p++) { const gap = F4.n / 2 ** p, k = Math.floor(b / gap + 1e-9); if (k * gap > a + 1e-9) return { p, pos: k * gap }; }
  return { p: 99, pos: 0 };
}
const boxLevels = () => Math.floor(Math.log2(F4.n / F4.L) + F4.extra + 1e-9);
const misses = pos => [[pos, pos + F4.L / 2], [pos + F4.L / 2, pos + F4.L]].map(([a, b]) => half(a, b).p > boxLevels());
const fig4 = new Fig("f4svg", (W, g) => {
  const { n, L } = F4, wide = W >= 560, R = 7, G = geometry(W, { n, rows: R, rowH: 31, y0: 24, air: 8, padR: wide ? 112 : 56 }), pos = F4.x * (n - L), mid = pos + L / 2, B = boxLevels(); F4.G = G; G.yR = G.ground; G.hR = 28;
  const lgL = Math.log2(n / L), dp = g.to("dp", lgL + F4.extra, { dur: 300 }), miss = misses(pos), x0 = G.X(pos), xm = G.X(mid), x1 = G.X(pos + L), xE = W - G.padR, xg = xE + 38, bad = miss[0] || miss[1];
  let h = levelLines(G, { lit: p => p === B }), over = T(xg, G.y0 - 8, "gap", { anchor: "end", size: 11, fill: C.cyan, op: 0.9 });
  h += line(G.padL, G.y0, xE, G.y0, { stroke: C.ink, sw: 1.5, op: 0.35 });
  for (let p = 1; p <= R; p++) over += T(xg, G.mid(p) + 4.5, fmt(n / 2 ** p, 1), { anchor: "end", size: 12.5, weight: p === B ? 700 : 500, fill: p === B ? C.yellow : C.cyan, op: p === B ? 1 : 0.7 });
  h += box(x0, x1 - x0, G.y0, Math.min(lgL, dp), dp, G.rowH, { c: bad ? C.red : C.lime });
  h += poles(G, 6, p => ({ c: C.cyan, w: poleWidth(p), op: p <= B ? 0.62 : 0.17 })) + line(G.padL, G.ground, xE, G.ground, { stroke: C.cyan, sw: 1.6, op: 0.6 });
  h += line(xm, G.y0, xm, G.yR, { stroke: C.ink, sw: 1.4, dash: "4 4", op: 0.7 });
  /* each rod covers half of the run; it rests on the tallest pole there */
  [[pos, mid], [mid, pos + L]].forEach(([a, b], j) => {
    const q = half(a, b); if (q.p === 0) { g.forget("hr" + j); return; }
    const c = miss[j] ? C.red : C.yellow, x = G.X(q.pos), y = g.to("hr" + j, G.mid(q.p), { dur: 150 });
    over += line(x, G.ground, x, G.mid(q.p), { stroke: c, sw: poleWidth(q.p) + 1.6, cap: "round" }) +
      halfRod(xm, j ? x1 : x0, j ? Math.min(xE, x1 + 40) : Math.max(G.padL, x0 - 40), y, c) + `<circle cx="${f1(x)}" cy="${f1(y)}" r="5" fill="${c}" stroke="${C.dark}" stroke-width="1.6"/>`;
  });
  h += rect(G.padL, G.yR, xE - G.padL, G.hR, { rx: 3, fill: "rgba(13,237,247,.10)" });
  over += rect(x0 + 0.6, G.yR, x1 - x0 - 1.2, G.hR, { rx: 3, fill: C.lime }) + (L * G.u > 128 ? T(xm, G.yR + 18.6, "run of length " + L, { fill: C.dark, weight: 700 }) : L * G.u > 16 ? T(xm, G.yR + 18.6, L, { fill: C.dark, weight: 700 }) : "");
  /* the gauge: what the depth of the box is made of */
  const yb = G.y0 + Math.min(lgL, dp) * G.rowH, ye = G.y0 + dp * G.rowH, xb = xg + 10;
  h += line(x1, ye, xb, ye, { stroke: bad ? C.red : C.lime, sw: 1.2, dash: "2 4", op: 0.7 }) + rect(xb, G.y0, 7, yb - G.y0, { fill: C.blue }) + rect(xb, yb, 7, ye - yb, { fill: C.green });
  if (wide) over += T(xb + 13, (G.y0 + yb) / 2 + 4, "lg(n/L)", { anchor: "start", size: 12 }) + (dp - lgL > 0.3 ? T(xb + 13, (yb + ye) / 2 + 4.5, "+ " + F4.extra, { anchor: "start", size: 13, weight: 700 }) : "");
  /* the two halves, as dimension lines */
  const yD = G.yR + G.hR + 9;
  [[x0, xm], [xm, x1]].forEach(([a, b]) => { over += line(a + 1.5, yD, b - 1.5, yD, { stroke: C.ink, sw: 1.3 }) + line(a + 1.5, yD - 4, a + 1.5, yD + 4, { stroke: C.ink, sw: 1.3 }) + line(b - 1.5, yD - 4, b - 1.5, yD + 4, { stroke: C.ink, sw: 1.3 }) + ((b - a) > 24 ? T((a + b) / 2, yD + 15, fmt(L / 2, 1), { size: 12 }) : ""); });
  /* the trail: every position of the middle that has been tried */
  const yT = yD + 27, tx = c => G.X(L / 2 + (n - L) * c / CELLS), tr = F4.trail; let a = 0;
  h += rect(tx(0), yT, tx(CELLS) - tx(0), 9, { rx: 4.5, fill: "rgba(234,242,255,.12)" });
  while (a < CELLS) { if (!tr[a]) { a++; continue; } let b = a; while (b < CELLS && tr[b] === tr[a]) b++; h += rect(tx(a), yT, tx(b) - tx(a), 9, { rx: a === 0 || b === CELLS ? 4.5 : 0, fill: tr[a] === 1 ? C.lime : C.red, op: 0.9 }); a = b; }
  over += `<circle cx="${f1(xm)}" cy="${f1(yT + 4.5)}" r="6" fill="${bad ? C.red : C.lime}" stroke="${C.dark}" stroke-width="2"/>`;
  return { h: yT + 18, html: h + over };
}, () => {
  const { n, L, extra } = F4, B = boxLevels(), gap = n / 2 ** B, done = F4.trail.filter(Boolean).length >= CELLS - 1, whole = Math.abs(Math.log2(n / L) - Math.round(Math.log2(n / L))) < 1e-9;
  $("f4Lv").textContent = L; document.querySelectorAll("#f4seg button").forEach(q => q.classList.toggle("on", +q.dataset.t === extra));
  $("f4go").innerHTML = F4.raf ? "&#x23F8; pause" : "&#x21C6; slide";
  const a = B < 1 ? "No pole reaches into this box. " : "The poles that reach into the box are " + hot(fmt(gap, 1)) + " apart, half the run is " + b_(fmt(L / 2, 1)) + " wide. ";
  say("f4cap", extra === 2 ? a + "So both rods land inside the box" + (done ? ", " + b_("in every position") + "." : ".") :
    extra === 1 ? a + (whole ? "Here one extra level is enough, because " + n + "/" + L + " is a power of two." : "Now and then a rod falls out of the box. One more level is needed.") :
    a + "A rod often falls out of the box.");
});
function f4mark(from, to) { const a = clamp(Math.round(from * CELLS), 0, CELLS - 1), b = clamp(Math.round(to * CELLS), 0, CELLS - 1); for (let c = Math.min(a, b); c <= Math.max(a, b); c++) { const q = misses((c + 0.5) / CELLS * (F4.n - F4.L)); F4.trail[c] = q[0] || q[1] ? 2 : 1; } }
function f4clear() { F4.trail = new Array(CELLS).fill(0); f4mark(F4.x, F4.x); }
function f4move(x) { f4mark(F4.x, x); F4.x = x; }
function f4stop() { cancelAnimationFrame(F4.raf); F4.raf = 0; }
function f4slide() {
  f4stop(); let last = performance.now(), ph = Math.acos(1 - 2 * F4.x), end = ph + 2 * Math.PI * 1.5;
  const tick = now => { ph += Math.min(60, now - last) / 7600 * 2 * Math.PI; last = now; f4move(0.5 - 0.5 * Math.cos(ph)); F4.raf = ph < end ? requestAnimationFrame(tick) : 0; fig4.paint(); };
  F4.raf = requestAnimationFrame(tick); fig4.paint();
}
function f4init() {
  f4clear();
  $("f4L").oninput = () => { F4.L = +$("f4L").value; f4clear(); fig4.paint(); };
  document.querySelectorAll("#f4seg button").forEach(q => q.onclick = () => { F4.extra = +q.dataset.t; f4clear(); if (F4.raf || REDUCED) fig4.paint(); else f4slide(); });
  $("f4go").onclick = () => { if (F4.raf) { f4stop(); fig4.paint(); } else f4slide(); };
  const sv = fig4.svg, at = e => (e.clientX - sv.getBoundingClientRect().left - F4.G.padL) / F4.G.u;
  sv.addEventListener("pointerdown", e => { const k = at(e), pos = F4.x * (F4.n - F4.L); f4stop(); F4.drag = k >= pos && k <= pos + F4.L ? k - pos : F4.L / 2; sv.setPointerCapture(e.pointerId); e.preventDefault(); f4move(clamp((k - F4.drag) / (F4.n - F4.L), 0, 1)); fig4.paint(); });
  sv.addEventListener("pointermove", e => { if (F4.drag == null) return; f4move(clamp((at(e) - F4.drag) / (F4.n - F4.L), 0, 1)); fig4.paint(); });
  const up = () => { F4.drag = null; }; sv.addEventListener("pointerup", up); sv.addEventListener("pointercancel", up);
  if (!REDUCED) whenSeen(sv, f4slide, 0.6);
}

/* ---------------------------------------------------------------- 5: one waiting run per level */
const CODE = ["take the first run in hand", "<b>for each</b> further run R:", "    p := level of the rod before R", "    <b>while</b> a run waits below level p:",
              "        merge it with the run in hand", "    run in hand waits on level p", "    take R in hand", "<b>while</b> a run waits:", "    merge the lowest with the run in hand"];
const CODE_LINES = { start: [0], power: [2], merge: [3, 4], push: [5, 6], final: [7, 8], done: [] };
const F6 = { k: 0, timer: 0 };
const fig6 = new Fig("f6svg", (W, g) => {
  const m = ST.m, { n, Ls, s, P, nodes, trace, stackBound, r } = m, k = clamp(F6.k, 0, trace.length - 1), st = trace[k], rows = stackBound;
  const G = geometry(W, { n, rows, rowH: clamp(214 / rows, 20, 42), y0: 34, air: 12, padL: 52 }), sh = G.rowH - 8, RH = 28; G.yR = G.ground; G.hR = RH;
  const ends = runEnds(m, G, g, 300), slow = { dur: 420 }, taken = new Map(st.stack.map(e => [e.P, e])), adding = st.kind === "power" || st.kind === "merge";
  /* where each run is now: on the ground, or on the level of its (merged) run */
  const lv = Ls.map(() => 0), cv = nodes[st.cur];
  st.stack.forEach(e => { for (let i = nodes[e.t].lo; i <= nodes[e.t].hi; i++) lv[i] = e.P; });
  if (!cv.leaf) for (let i = cv.lo; i <= cv.hi; i++) lv[i] = cv.P;
  const rodAt = new Set(st.stack.map(e => nodes[e.t].hi)); if (adding) rodAt.add(st.i - 1);            /* runs with a rod in their middle: number moves aside */
  let h = "", over = "";
  for (let p = 1; p <= rows; p++) {
    const on = taken.has(p), y = G.mid(p), next = adding && st.p === p;
    h += rect(G.padL - 4, G.top(p) + 1.5, W - G.padR - G.padL + 8, G.rowH - 3, { rx: 6, fill: next ? "rgba(255,255,0,.13)" : "rgba(13,237,247,.045)", stroke: next ? C.yellow : "rgba(13,237,247,.16)", sw: next ? 1.4 : 1 }) +
         T(12, y + 4.6, p, { size: 13, weight: 700, fill: next ? C.yellow : C.lime }) + `<circle cx="34" cy="${f1(y)}" r="5.5" fill="${on ? C.lime : "none"}" stroke="${on ? C.lime : C.muted}" stroke-width="1.5" opacity="${on ? 1 : 0.6}"/>`;
  }
  h += poles(G, Math.min(rows, 9), (p, pos) => ({ c: C.cyan, w: poleWidth(p), op: 0.12 })) + line(G.padL, G.ground, W - G.padR, G.ground, { stroke: C.cyan, sw: 1.6, op: 0.45 });
  over += T(6, 15, `waiting: <tspan fill="${C.lime}" font-weight="700">${st.stack.length}</tspan> of at most ${stackBound}`, { anchor: "start", size: 13, fill: C.muted });
  /* finished merges stay as a record of the cost */
  for (let j = 0; j <= k; j++) if (trace[j].kind === "merge" || trace[j].kind === "final") { const v = nodes[trace[j].cur], now = j === k; h += slab(G.X(v.s), G.X(v.e), G.mid(v.P) - sh / 2, sh, ends, { op: now ? 0 : 0.27, stroke: C.muted }); }
  Ls.forEach((L, i) => {
    const y = g.to("y" + i, lv[i] ? G.mid(lv[i]) - sh / 2 : G.yR, slow), hh = g.to("h" + i, lv[i] ? sh : RH, slow), x = ends[i], w = ends[i + 1] - x, read = i <= st.read || i === st.i && adding, seen = i <= st.read;
    if (lv[i]) h += rect(x + 0.6, G.yR, w - 1.2, RH, { rx: 3, fill: col(i), op: 0.13 });
    over += rect(x + 0.6, y, w - 1.2, hh, { rx: 3, fill: col(i), op: g.to("o" + i, seen ? 1 : read ? 0.75 : 0.22, { dur: 200 }) }) + (w * (rodAt.has(i) && lv[i] ? 0.5 : 1) >= 8.5 * String(L).length + 3 ? T(x + w * g.to("tx" + i, rodAt.has(i) && lv[i] ? 0.25 : 0.5, slow), y + hh / 2 + 4.6, L, { fill: C.dark, weight: 700, op: read ? 1 : 0.6 }) : "");
  });
  st.stack.forEach(e => {      /* a waiting run: its rod reaches out to the part that is still missing */
    const v = nodes[e.t], y = G.mid(e.P), o = g.to("w" + e.b, 1, { from: 0, dur: 250, wait: 300 });
    over += rect(G.X(v.s) - 1, y - sh / 2 - 1.5, (v.e - v.s) * G.u + 2, sh + 3, { rx: 5, stroke: C.cyan, sw: 2, op: o }) + rod(middle(ends, e.b - 1), middle(ends, e.b), y, C.ink, { op: 0.95 * o, sw: 2, hh: 6.5 });
  });
  const cy = g.to("cy" + cv.lo + "-" + (cv.leaf ? "g" : ""), cv.leaf ? G.yR + RH / 2 : G.mid(cv.P), slow), ch = cv.leaf ? RH : sh;
  over += rect(G.X(cv.s) - 2, cy - ch / 2 - 2, (cv.e - cv.s) * G.u + 4, ch + 4, { rx: 6, stroke: C.yellow, sw: 2.8, op: g.to("cur" + k, 1, { from: 0, dur: 160, wait: st.kind === "merge" || st.kind === "final" ? 260 : 0 }) });
  if (adding) {
    const y = g.to("rod" + st.i, G.mid(st.p), { from: 18, dur: 700, ease: "bounce" }), gap = n / 2 ** st.p, pos = (Math.floor((s[st.i - 1] + Ls[st.i - 1] / 2) / gap + 1e-9) + 1) * gap;
    h += line(G.X(pos), G.ground, G.X(pos), G.mid(st.p), { stroke: C.yellow, sw: poleWidth(st.p) + 0.8, cap: "round", op: 0.85 });
    over += rod(middle(ends, st.i - 1), middle(ends, st.i), y, C.yellow, { sw: 2.8, hh: 8 }) + rect(G.X(s[st.i]) + 1, G.yR - 2, Ls[st.i] * G.u - 2, RH + 4, { rx: 6, stroke: C.ink, sw: 1.5, dash: "4 4" });
  }
  const xh = clamp((G.X(cv.s) + G.X(cv.e)) / 2, 40, W - 40), xn = adding ? clamp(G.X(s[st.i] + Ls[st.i] / 2), 40, W - 24) : 0;
  over += T(xh, G.yR + RH + 17, st.kind === "done" ? "sorted" : "in hand", { size: 11.5, fill: C.yellow });
  if (adding && xn - xh > 44) over += T(xn, G.yR + RH + 17, "new", { size: 11.5, fill: C.ink });
  return { h: G.yR + RH + 26, html: h + over };
}, () => {
  const { n, Ls, nodes, trace, stackBound, maxStack, M } = ST.m, k = clamp(F6.k, 0, trace.length - 1), st = trace[k], low = st.stack.length ? st.stack[st.stack.length - 1].P : 0, cost = nodes[st.cur].e - nodes[st.cur].s;
  const next = () => low > st.p ? "A run waits below, on level " + b_(low) + ": finish this merge first." : "No run waits below level " + st.p + ".";
  say("f6cap", {
    start: () => "The first run (length " + b_(Ls[0]) + ") is in hand. No run is waiting.",
    power: () => "A new run of length " + b_(Ls[st.i]) + ". The rod in front of it lands on level " + hot(st.p) + ". " + next(),
    merge: () => "The run in hand climbs to level " + b_(st.popped) + " and joins the run that waited there. Cost " + b_(cost) + ". " + next(),
    push: () => "Level " + hot(st.p) + " is free: the run in hand waits there for its right part. The new run is in hand.",
    final: () => "No new runs. Finish the waiting merges from the bottom up: level " + b_(st.popped) + " is done, cost " + b_(cost) + ".",
    done: () => "Sorted, for " + b_(M) + " in total. Never more than " + b_(plural(maxStack, "run")) + " had to wait, and there is room for " + b_(stackBound) + "."
  }[st.kind]());
  say("f6code", CODE.map((l, i) => '<span class="cl' + (CODE_LINES[st.kind].includes(i) ? " active" : "") + '">' + l + "</span>").join(""));
  $("f6scrub").max = trace.length - 1; $("f6scrub").value = k; $("f6no").textContent = "step " + k + " / " + (trace.length - 1);
  $("f6prev").disabled = k === 0; $("f6next").disabled = k === trace.length - 1; $("f6play").innerHTML = F6.timer ? "&#x23F8; pause" : "&#x25B6; play";
  leanStep();
});
function f6stop() { clearInterval(F6.timer); F6.timer = 0; }
function f6set(k) {
  k = clamp(k, 0, ST.m.trace.length - 1); if (k < F6.k || k > F6.k + 1) fig6.g.forget("w", "rod", "cur", "cy"); else fig6.g.forget("rod" + (ST.m.trace[k].kind === "power" ? ST.m.trace[k].i : "-"));
  F6.k = k; if (k === ST.m.trace.length - 1) f6stop(); fig6.paint();
}
function f6init() {
  $("f6prev").onclick = () => { f6stop(); f6set(F6.k - 1); };
  $("f6next").onclick = () => { f6stop(); f6set(F6.k + 1); };
  $("f6reset").onclick = () => { f6stop(); f6set(0); };
  $("f6scrub").oninput = () => { f6stop(); f6set(+$("f6scrub").value); };
  $("f6play").onclick = () => { if (F6.timer) { f6stop(); fig6.paint(); return; } if (F6.k >= ST.m.trace.length - 1) f6set(0); F6.timer = setInterval(() => f6set(F6.k + 1), 1500); f6set(F6.k + 1); };
}

/* ---------------------------------------------------------------- the map of the proof: connectors */
function mapLines() {
  const map = $("pmap"), sv = $("pmapsvg"); if (!map || !sv) return;
  const R = map.getBoundingClientRect(); let h = "";
  sv.setAttribute("viewBox", `0 0 ${f1(R.width)} ${f1(R.height)}`); sv.style.width = R.width + "px"; sv.style.height = R.height + "px";
  if (getComputedStyle(sv).display !== "none") map.querySelectorAll("[data-needs]").forEach(top => top.dataset.needs.split(" ").forEach(id => {
    const a = top.getBoundingClientRect(), z = $(id).getBoundingClientRect(), ax = a.left + a.width / 2, zx = z.left + z.width / 2, lo = Math.max(a.left, z.left) + 14, hi = Math.min(a.right, z.right) - 14;
    let x0, x1; if (lo < hi) x0 = x1 = clamp((ax + zx) / 2, lo, hi); else { x0 = clamp(zx, a.left + 18, a.right - 18); x1 = clamp(ax, z.left + 18, z.right - 18); }
    const y0 = a.bottom - R.top, y1 = z.top - R.top; x0 -= R.left; x1 -= R.left; const q = (y1 - y0) * 0.5;
    h += `<path d="M${f1(x1)},${f1(y1)} C${f1(x1)},${f1(y1 - q)} ${f1(x0)},${f1(y0 + q)} ${f1(x0)},${f1(y0 + 5)}" fill="none" stroke="${C.lime}" stroke-width="2" opacity=".75"/><path d="M${f1(x0 - 4.5)},${f1(y0 + 8)} L${f1(x0)},${f1(y0 + 1)} L${f1(x0 + 4.5)},${f1(y0 + 8)} Z" fill="${C.lime}"/>`;
  }));
  sv.innerHTML = h;
}

/* ---------------------------------------------------------------- input */
const PRESETS = [
  { key: "example", name: "talk example", runs: [5, 3, 3, 14, 1, 2] },
  { key: "doubling", name: "doubling lengths", runs: [1, 2, 4, 8, 16, 32] },
  { key: "equal", name: "eight equal runs", runs: [4, 4, 4, 4, 4, 4, 4, 4] },
  { key: "giant", name: "one giant, many tiny", runs: [1, 1, 1, 40, 1, 1, 1, 1] },
  { key: "stairs", name: "a staircase", runs: [8, 7, 6, 5, 4, 3, 2, 1] },
  { key: "sorted", name: "almost sorted", runs: [30, 1, 1] },
  { key: "showcase", name: "showcase example", runs: [7, 3, 1, 1, 6, 16, 6, 1, 3, 6] },
  { key: "custom", name: "(your own runs)" }
];
function setRuns(runs, preset, dragging) {
  const same = ST.m && runs.length === ST.m.r;
  ST.runs = runs.slice(); ST.m = psModel(ST.runs);
  if (!dragging) { F1.stop(); F1.tried = 0; F2.stop(); if (!same) FIGS.forEach(f => f.g.forget("b", "m", "lg", "pay", "y", "h", "o")); }
  F1.hot = null; F2.hb = dragging && F2.drag > 0 ? F2.drag : -1; F2.fresh = false;
  F6.k = 0; f6stop(); fig6.g.forget("w", "rod", "cur", "cy");
  $("runsIn").value = ST.runs.join(" "); $("runsErr").textContent = ""; $("presetSel").value = preset || "custom";
  if (ST.ready && !/^#(lean|L-)/.test(location.hash)) try { history.replaceState(null, "", "#runs=" + ST.runs.join(",")); } catch (_) {}
  chips(); if (FB.i >= 0) { clearTimeout(FB.timer); FB.k = 99; FB.i = clamp(FB.i, 0, ST.m.r - 1); }
  leanExamples(); renderAll();
}
function inputInit() {
  $("presetSel").innerHTML = PRESETS.map(p => '<option value="' + p.key + '">' + p.name + (p.runs ? ": " + p.runs.join(" ") : "") + "</option>").join("");
  $("presetSel").onchange = () => { const p = PRESETS.find(q => q.key === $("presetSel").value); if (p && p.runs) setRuns(p.runs, p.key); };
  const apply = () => { const r = parseRuns($("runsIn").value); if (r.err) { $("runsErr").textContent = r.err; return; } setRuns(r.runs, "custom"); };
  $("runsSet").onclick = apply; $("runsIn").addEventListener("keydown", e => { if (e.key === "Enter") apply(); });
  $("runsShake").onclick = shake;
  const read = () => { const m = /runs=([\d,]+)/.exec(location.hash), r = m && parseRuns(m[1]); if (!r || !r.runs) return false;
    const p = PRESETS.find(q => q.runs && q.runs.join() === r.runs.join()); if (!ST.m || r.runs.join() !== ST.runs.join()) setRuns(r.runs, p ? p.key : "custom"); return true; };
  if (!read()) setRuns(PRESETS[0].runs, "example");
  window.addEventListener("hashchange", read);
}
function gripInit() {
  document.querySelectorAll(".grip").forEach(g => g.addEventListener("pointerdown", e => {
    const start = e.clientX, w0 = (g.closest(".wide") || g.closest(".fig")).getBoundingClientRect().width;
    g.setPointerCapture(e.pointerId); g.classList.add("drag"); e.preventDefault();
    const move = ev => document.documentElement.style.setProperty("--figw", clamp(w0 + 2 * (ev.clientX - start), 380, window.innerWidth - 32) + "px");
    const up = () => { g.classList.remove("drag"); g.removeEventListener("pointermove", move); g.removeEventListener("pointerup", up); g.removeEventListener("pointercancel", up); };
    g.addEventListener("pointermove", move); g.addEventListener("pointerup", up); g.addEventListener("pointercancel", up);
  }));
}
/* An address such as …#lean or …#L-no_tie: go there.  Again when the fonts are there, because then everything above
   gets its final height, unless the reader has moved on by then. */
function land() {
  const id = decodeURIComponent(location.hash.slice(1)); let moved = false; if (!id || !document.getElementById(id)) return;
  ["wheel", "touchstart", "pointerdown", "keydown"].forEach(e => window.addEventListener(e, () => { moved = true; }, { once: true, passive: true }));
  const go = () => { if (!moved) leanGo(id, false, true); };
  go(); window.addEventListener("load", () => setTimeout(go, 30)); if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => setTimeout(go, 60));
}
function init() {
  leanInit();
  dragRuns(fig1, F1); dragRuns(fig2, F2); f4init(); f6init(); gripInit(); inputInit(); figAinit();
  document.querySelectorAll("#f2seg button").forEach(q => q.onclick = () => { clearTimeout(F2.timer); f2go(+q.dataset.t, true); });
  $("f2replay").onclick = f2play; $("f1replay").onclick = () => { F1.stop(); if (REDUCED) return; F1.intro = true; F1.t0 = performance.now(); fig1.paint(); };
  if (!REDUCED) { F1.intro = true; F1.t0 = performance.now() + 250; fig1.paint(); F2.st = 0; whenSeen(fig2.svg, f2play, 0.5); }
  FB.i = 0; FB.k = 99; figB.paint(); if (!REDUCED) whenSeen(figB.svg, () => climb(0, ST.m.r));
  let rz = 0; const ro = new ResizeObserver(() => { cancelAnimationFrame(rz); rz = requestAnimationFrame(() => { FIGS.forEach(f => f.frame()); mapLines(); }); });
  document.querySelectorAll(".stage").forEach(st => ro.observe(st)); if ($("pmap")) ro.observe($("pmap"));
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { renderAll(); mapLines(); });
  ST.ready = true; land();
}
init();
