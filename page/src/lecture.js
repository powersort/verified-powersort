/* The drawing follows the animation at wild-inter.net/teaching/animations/merge-cost-bound (tree → slabs → piles →
   midpoint intervals → halves → sieves → bound); here it advances step by step, with the argument next to it. */
const $ = id => document.getElementById(id);
const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
const smooth = x => { x = clamp(x, 0, 1); return x * x * (3 - 2 * x); };
const seg01 = (t, a, b) => clamp((t - a) / (b - a), 0, 1);
const f = x => (+x).toFixed(1);
const num = (x, k = 2) => String(+(+x).toFixed(k));
const PAL = ["#0DEDF7", "#E44BFF", "#00D600", "#FF4DA6", "#B5FF00", "#A66BFF", "#FFF033", "#3D8CFF", "#FF5A5A", "#8CFFA9", "#FF9BD0", "#E8C24A", "#73C0FF", "#FFAB73"];
const col = i => PAL[i % PAL.length];
const C = { cyan: "#0DEDF7", lime: "#B5FF00", yellow: "#FFFF00", ink: "#EAF2FF", muted: "#A9BCE8", dark: "#001C6B", faint: "rgba(13,237,247,.10)" };
const TX = (x, y, s, o) => `<text x="${f(x)}" y="${f(y)}" font-size="${(o && o.size) || 13}" text-anchor="${(o && o.anchor) || "middle"}" fill="${(o && o.fill) || C.ink}"` +
  ` font-weight="${(o && o.weight) || 500}" opacity="${o && o.op != null ? o.op : 1}">${s}</text>`;
const plural = (k, w) => k + " " + w + (k === 1 ? "" : "s");

const ST = { runs: [5, 3, 3, 14, 1, 2], m: null };
const AV = { T: 0, step: 0, raf: 0, speed: 1, S: null, focus: 0, geo: null };

/* Powersort's merge tree, top-down along the global grid: a merge sits in the row of its power */
function treeGlobal(R) {
  const mu = R.map(([a, b]) => (a + b) / 2), n = R[R.length - 1][1], nodes = [];
  const rec = (i, j, lo, hi, d, parent) => {
    if (i === j) { nodes.push({ l: R[i][0], r: R[i][1], leaf: true, parent }); return nodes.length - 1; }
    const p = (lo + hi) / 2;
    if (p <= mu[i]) return rec(i, j, p, hi, d + 1, parent);
    if (p > mu[j]) return rec(i, j, lo, p, d + 1, parent);
    let k = i + 1; while (!(mu[k - 1] < p && p <= mu[k])) k++;
    const id = nodes.length;
    nodes.push({ l: R[i][0], r: R[j][1], g: R[k][0], row: d, parent });
    nodes[id].kids = [rec(i, k - 1, lo, p, d + 1, id), rec(k, j, p, hi, d + 1, id)];
    return id;
  };
  rec(0, R.length - 1, 0, n, 1, -1);
  return nodes;
}

/* the sieves, simulated: a half falls as soon as no tick of its level lies in it */
const SV = { release: 0.7, fall: 0.26, osc: 2.6, pause: 0.3 };
const wave = u => { u -= Math.floor(u); return u < 0.25 ? u / 0.25 : u < 0.75 ? 1 - (u - 0.25) / 0.25 : -1 + (u - 0.75) / 0.25; };
function sieveSetup(S) {
  const { R, n, Dmax } = S, halves = [];
  R.forEach(([a, b], i) => {
    const mid = (a + b) / 2;
    if (i > 0) halves.push({ run: i, a, b: mid, side: "L" });
    if (i < R.length - 1) halves.push({ run: i, a: mid, b, side: "R" });
  });
  const sp = d => n / 2 ** d;
  const blocked = (h, d, o) => { const s = sp(d), k = Math.ceil((h.a - o) / s - 1e-9); return k * s + o <= h.b + 1e-9; };
  for (const h of halves) { h.moves = []; h.row = 0; h.free = 0; }
  const drop = (h, t) => { h.moves.push({ t, from: h.row, to: h.row + 1 }); h.row++; h.free = t + SV.fall; };
  /* first, the sieves stand still: every half falls as far as its actual position lets it */
  let t0 = SV.release;
  for (const h of halves) { let t = SV.release; do { drop(h, t); t = h.free; } while (h.row < Dmax && !blocked(h, h.row, 0)); t0 = Math.max(t0, t); }
  t0 += SV.pause;
  /* then all sieves swing together, each by half its tick distance to either side, until
     nothing has fallen for one full swing: then every half has tried every placement */
  const off = (d, t) => sp(d) / 2 * wave((t - t0) / SV.osc), dt = SV.osc / Math.max(1200, 8 * n);
  let lastLand = t0;
  for (let t = t0; t - lastLand <= SV.osc + dt && t < t0 + 60 * SV.osc; t += dt)
    for (const h of halves) if (t >= h.free && h.row < Dmax && !blocked(h, h.row, off(h.row, t))) { drop(h, t); lastLand = h.free; }
  const half = SV.osc / 2, shakeEnd = t0 + Math.max(2, Math.ceil((lastLand - t0) / half - 1e-9)) * half;   /* stop when the sieves are back in place */
  for (const h of halves) h.final = h.row;
  S.halves = halves; S.sp = sp;
  S.sieve = { t0, shakeEnd, end: shakeEnd + 0.7, off: (d, t) => t > t0 && t < shakeEnd ? off(d, t) : 0 };
}
function halfRow(h, t) {
  let r = 0;
  for (const m of h.moves) { if (t < m.t) break; const u = (t - m.t) / SV.fall; if (u < 1) return m.from + u * u; r = m.to; }
  return r;
}

function setup() {
  const m = ST.m, n = m.n, R = m.Ls.map((L, i) => [m.s[i], m.s[i] + L]), T = treeGlobal(R);
  const leafOf = new Map(); T.forEach((v, id) => { if (v.leaf) leafOf.set(v.l, id); });
  const anc = R.map(([a]) => { const out = []; let v = T[leafOf.get(a)]; while (v.parent >= 0) { out.push(v.parent); v = T[v.parent]; } return out; });
  const depth = anc.map(a => a.length), rows = Math.max(1, ...T.filter(v => !v.leaf).map(v => v.row));
  const S = { R, n, T, anc, depth, cost: m.M, dRest: m.dBound, rows, Dmax: Math.max(...m.dBound), scenes: [] };
  const add = (key, label, dur, o) => S.scenes.push(Object.assign({ key, label, dur }, o || {}));
  add("tree", "tree", 1.2); add("color", "cost", 2.6); add("piles", "piles", 3.2);
  if (R.length > 1) {
    add("intervals", "powers", 2.8); add("split", "halves", 2.2);
    sieveSetup(S);
    add("sieve", "sieves", S.sieve.end);
    add("bound", "bound", 3.2);
  }
  let t = 0; for (const sc of S.scenes) { sc.start = t; t += sc.dur; } S.total = t;
  const sv = S.scenes.find(x => x.key === "sieve"); S.sieveStart = sv ? sv.start : Infinity;
  AV.S = S;
}

/* a short note inside the picture, with a line to what it is about */
function note(W, tx, ty, text, dir) {
  const w = text.length * 7.3 + 18, h = 22, ly = ty + (dir === "down" ? 30 : -30 - h), lx = clamp(tx - w / 2, 6, W - w - 6);
  return `<line x1="${f(tx)}" y1="${f(ty)}" x2="${f(tx)}" y2="${f(dir === "down" ? ly : ly + h)}" stroke="${C.yellow}" stroke-width="1.4"/>` +
         `<circle cx="${f(tx)}" cy="${f(ty)}" r="2.6" fill="${C.yellow}"/>` +
         `<rect x="${f(lx)}" y="${f(ly)}" width="${f(w)}" height="${h}" rx="6" fill="${C.dark}" stroke="${C.yellow}" stroke-width="1.4"/>` +
         TX(lx + w / 2, ly + 15.5, text, { size: 12.5, fill: C.yellow, weight: 600 });
}

function draw(W, T) {
  const S = AV.S, { R, n, depth, anc, dRest } = S, tree = S.T, m = ST.m, F = AV.focus;
  const sc = S.scenes, idx = sc.findIndex(s => T < s.start + s.dur - 1e-9), cur = idx < 0 ? sc.length - 1 : idx;
  const at = k => { const s = sc.find(x => x.key === k); return s ? clamp((T - s.start) / s.dur, 0, 1) : 0; };
  const reached = k => { const s = sc.find(x => x.key === k); return s ? T >= s.start : false; };
  const pColor = at("color"), pPiles = at("piles"), pInt = at("intervals"), pSplit = at("split"), pBound = at("bound");
  const tS = T - S.sieveStart;
  const small = W < 560, padL = small ? 78 : 74, padR = small ? 16 : 112, u = (W - padL - padR) / n, X = k => padL + k * u;
  const BH = 18, rowH = 58, top = 64;
  const pileH = (S.Dmax + 1.6) * BH + 16, treeH = Math.max(S.rows * rowH, pileH);
  const rowY = d => top + (d - 1) * rowH, leafY = top + treeH;
  const ivY = leafY + BH + 28, sieveTop = ivY + 44, sieveH = 32, sieveY = d => sieveTop + (d - 1) * sieveH;
  const lift = treeH - pileH, liftNow = lift * smooth(seg01(pPiles, 0.82, 1));
  const H = Math.max(leafY + BH + 30, sieveTop + (S.Dmax - 1) * sieveH + 30 - lift) + 50;
  AV.geo = { padL, u, n };
  let back = "", body = "", over = "", notes = "";
  const [fa, fb] = R[F], fx = X((fa + fb) / 2), Lf = fb - fa;
  /* the tree */
  const edgesOp = 1 - smooth(pPiles * 3);
  if (edgesOp > 0.003) for (const v of tree) if (v.parent >= 0) {
    const p = tree[v.parent], px = X(p.g), py = rowY(p.row) + BH / 2, cx = v.leaf ? X((v.l + v.r) / 2) : X(v.g), cy = v.leaf ? leafY : rowY(v.row) + BH / 2;
    back += `<line x1="${f(cx)}" y1="${f(cy)}" x2="${f(px)}" y2="${f(py)}" stroke="${C.cyan}" stroke-width="2.4" stroke-linecap="round" opacity="${(0.45 * edgesOp).toFixed(3)}"/>`;
  }
  /* slabs: merge × run; in the tree, then falling onto the run */
  R.forEach(([a, b], i) => anc[i].forEach((id, k) => {
    const v = tree[id], yT = rowY(v.row), yP = leafY - (k + 1) * BH;
    const st = 0.08 + 0.55 * k / Math.max(1, S.rows), y = yT + (yP - yT) * smooth(seg01(pPiles, st, st + 0.42));
    const cAmt = smooth(seg01(pColor, 0.1 + 0.5 * (v.row - 1) / Math.max(1, S.rows), 0.5 + 0.5 * (v.row - 1) / Math.max(1, S.rows)));
    const x = X(a) + 0.6, w = Math.max(1, (b - a) * u - 1.2);
    body += `<rect x="${f(x)}" y="${f(y)}" width="${f(w)}" height="${BH}" fill="${C.faint}" stroke="rgba(13,237,247,.35)" stroke-width=".8"/>`;
    if (cAmt > 0) body += `<rect x="${f(x)}" y="${f(y)}" width="${f(w)}" height="${BH}" fill="${col(i)}" opacity="${(0.88 * cAmt).toFixed(3)}" stroke="${C.dark}" stroke-width=".9"/>`;
  }));
  if (edgesOp > 0.003) for (const v of tree) if (!v.leaf) {
    const y = rowY(v.row);
    over += `<g opacity="${edgesOp.toFixed(3)}"><rect x="${f(X(v.l))}" y="${y}" width="${f((v.r - v.l) * u)}" height="${BH}" rx="3" fill="none" stroke="${C.cyan}" stroke-width="1.5"/>` +
            `<circle cx="${f(X(v.g))}" cy="${y + BH / 2}" r="6" fill="${C.dark}" stroke="${C.cyan}" stroke-width="1.8"/></g>`;
  }
  /* the runs */
  R.forEach(([a, b], i) => {
    body += `<rect x="${f(X(a) + 0.6)}" y="${leafY}" width="${f(Math.max(1, (b - a) * u - 1.2))}" height="${BH}" rx="2" fill="${col(i)}"/>` +
            ((b - a) * u >= 14 ? TX(X((a + b) / 2), leafY + 13.5, b - a, { fill: C.dark, weight: 700, size: 12.5 }) : "");
  });
  /* pile heights */
  const annOp = smooth(seg01(pPiles, 0.8, 1)), numOp = annOp * (1 - smooth(seg01(pBound, 0, 0.3)));
  if (numOp > 0.003) R.forEach(([a, b], i) => { if ((b - a) * u >= 11) over += TX(X((a + b) / 2), leafY - depth[i] * BH - 5, depth[i], { op: numOp, size: 12.5, weight: 600 }); });
  if (R.length > 1 && reached("intervals")) {
    const mid = i => (R[i][0] + R[i][1]) / 2, gap = 3 * smooth(seg01(pSplit, 0.15, 0.5)), recol = smooth(seg01(pSplit, 0.4, 0.8));
    if (tS < 0) {
      for (let k = 1; k < R.length; k++) {
        const x0 = X(mid(k - 1)), x1 = X(mid(k)), xb = X(R[k][0]);
        const g0 = smooth(seg01(pInt, 0.05 + 0.6 * (k - 1) / R.length, 0.35 + 0.6 * (k - 1) / R.length)), xe = x0 + (x1 - x0) * g0, y = ivY;
        if (g0 <= 0) continue;
        let s = `<line x1="${f(x0)}" x2="${f(x0)}" y1="${leafY + BH / 2}" y2="${y + 6}" stroke="${C.cyan}" stroke-width="1.1" stroke-dasharray="3 3" opacity=".7"/>`;
        if (g0 >= 1) s += `<line x1="${f(x1)}" x2="${f(x1)}" y1="${leafY + BH / 2}" y2="${y + 6}" stroke="${C.cyan}" stroke-width="1.1" stroke-dasharray="3 3" opacity=".7"/>`;
        if (pSplit <= 0) {
          s += `<path d="M${f(x0 + 5)},${y - 6} Q${f(x0)},${y} ${f(x0 + 5)},${y + 6} M${f(x0 + 1.5)},${y} L${f(xe)},${y}` +
               (g0 >= 1 ? ` M${f(x1 - 4)},${y - 6} L${f(x1)},${y - 6} L${f(x1)},${y + 6} L${f(x1 - 4)},${y + 6}` : "") + `" fill="none" stroke="${C.cyan}" stroke-width="2.4"/>`;
          if (g0 >= 1) s += TX((x0 + x1) / 2, y - 9, m.P[k], { size: 13.5, weight: 700, fill: C.cyan, op: smooth(seg01(pInt, 0.7, 1)) });
        } else {
          const cL = recol > 0 ? col(k - 1) : C.cyan, cR = recol > 0 ? col(k) : C.cyan;
          s += `<path d="M${f(x0 + 5)},${y - 6} Q${f(x0)},${y} ${f(x0 + 5)},${y + 6} M${f(x0 + 1.5)},${y} L${f(xb - gap)},${y}" fill="none" stroke="${cL}" stroke-width="2.4"/>` +
               `<path d="M${f(xb + gap)},${y} L${f(x1)},${y} M${f(x1 - 4)},${y - 6} L${f(x1)},${y - 6} L${f(x1)},${y + 6} L${f(x1 - 4)},${y + 6}" fill="none" stroke="${cR}" stroke-width="2.4"/>`;
        }
        body += s;
      }
      if (pSplit > 0.6) {
        const op = smooth(seg01(pSplit, 0.6, 0.95));
        R.forEach(([a, b], i) => {
          if ((b - a) * u / 2 < 24) return;
          const lab = x => TX(X(x), ivY + 18, num((b - a) / 2, 1), { size: 11.5, fill: col(i), op });
          if (i > 0) body += lab((3 * a + b) / 4);
          if (i < R.length - 1) body += lab((a + 3 * b) / 4);
        });
      }
    }
    if (tS >= 0) {
      const rowsOp = smooth(seg01(tS, 0, SV.release)), shaking = tS > S.sieve.t0 && tS < S.sieve.shakeEnd;
      for (let d = 1; d <= S.Dmax; d++) {
        const y = sieveY(d), s = S.sp(d), act = shaking, o = S.sieve.off(d, tS), c = act ? C.yellow : C.lime, sw = act ? 2.1 : 1.7;
        let g = `<line x1="${f(X(0) - 10)}" x2="${f(X(n) + 10)}" y1="${y}" y2="${y}" stroke="${c}" stroke-width="${sw}"/>`;
        for (let k = Math.floor((-10 / u - o) / s); k * s + o <= n + 10 / u; k++) {
          const x = X(k * s + o);
          if (x < X(0) - 10 || x > X(n) + 10) continue;
          g += `<line x1="${f(x)}" x2="${f(x)}" y1="${y - 7}" y2="${y + 5}" stroke="${c}" stroke-width="${sw}"/>`;
        }
        g += TX(8, y + 4.5, "sieve " + d, { anchor: "start", size: 12.5, fill: act ? C.yellow : C.lime, weight: 600 }) +
             (small ? "" : TX(X(n) + 18, y + 4.5, "every " + num(s, 3), { anchor: "start", size: 11.5, fill: act ? C.yellow : C.muted }));
        back += `<g opacity="${rowsOp.toFixed(3)}">${g}</g>`;
      }
      if (shaking) over += TX((X(0) + X(n)) / 2, ivY + 16, small ? "every placement is tried" : "every placement is tried: a half falls as soon as it fits between two ticks", { size: 12.5, fill: C.yellow, weight: 600 });
      for (const h of S.halves) {
        const r = halfRow(h, tS), y = r <= 0 ? ivY : r < 1 ? ivY + (sieveY(1) - 9 - ivY) * r : sieveY(Math.floor(r)) - 9 + (r % 1) * sieveH;
        const x0 = X(h.a) + (h.side === "R" ? 0 : 1.5), x1 = X(h.b) - (h.side === "L" ? 0 : 1.5), c = col(h.run), sw = h.run === F ? 3.4 : 2.6;
        body += h.side === "L"
          ? `<path d="M${f(x0)},${f(y)} L${f(x1)},${f(y)} M${f(x1 - 4)},${f(y - 5)} L${f(x1)},${f(y - 5)} L${f(x1)},${f(y + 5)} L${f(x1 - 4)},${f(y + 5)}" fill="none" stroke="${c}" stroke-width="${sw}"/>`
          : `<path d="M${f(x0 + 5)},${f(y - 5)} Q${f(x0)},${f(y)} ${f(x0 + 5)},${f(y + 5)} M${f(x0 + 1.5)},${f(y)} L${f(x1)},${f(y)}" fill="none" stroke="${c}" stroke-width="${sw}"/>`;
      }
      R.forEach(([a, b], i) => {
        const hs = S.halves.filter(h => h.run === i);
        if (!hs.length || tS < S.sieve.shakeEnd) return;
        over += TX(X((a + b) / 2), sieveY(hs[0].final) + 18, hs[0].final, { size: 13, weight: 700, fill: col(i) });
      });
    }
    if (pBound > 0) {
      const op = smooth(seg01(pBound, 0, 0.4));
      let s = "";
      R.forEach(([a, b], i) => {
        const hD = dRest[i] * BH, g = smooth(seg01(pBound, 0.05 + 0.4 * i / R.length, 0.3 + 0.4 * i / R.length));
        s += `<rect x="${f(X(a) + 1.5)}" y="${f(leafY - hD * g)}" width="${f(Math.max(1, (b - a) * u - 3))}" height="${f(hD * g)}" fill="none" stroke="${C.lime}" stroke-width="1.7" stroke-dasharray="5 4"/>`;
        if (g >= 1 && (b - a) * u >= 14) s += TX(X((a + b) / 2), leafY - hD - 5, ((b - a) * u >= 46 ? depth[i] + " ≤ " : "") + dRest[i], { size: 12.5, weight: 600, fill: C.lime });
      });
      over += `<g opacity="${op.toFixed(3)}">${s}</g>`;
    }
  }
  /* the run we follow, and the notes that belong to the current step */
  const yTopF = leafY - Math.max(depth[F], pBound > 0 ? dRest[F] : 0) * BH - 20;
  const hF = S.halves ? S.halves.filter(h => h.run === F) : [];
  const yBotF = tS >= 0 && hF.length ? sieveY(Math.max(1, ...hF.map(h => Math.ceil(halfRow(h, tS))))) + 24 : reached("intervals") ? ivY + 24 : leafY + BH + 6;
  const up = smooth(seg01(pPiles, 0.6, 0.98)), boxTop = Math.min(yTopF, rowY(1) - 6) * (1 - up) + yTopF * up;
  over += `<rect x="${f(X(fa) - 2)}" y="${f(boxTop)}" width="${f((fb - fa) * u + 4)}" height="${f(Math.max(BH + 10, yBotF - boxTop))}" rx="4" fill="none" stroke="${C.yellow}" stroke-width="1.5" stroke-dasharray="4 3" opacity=".9"/>`;
  const here = sc[clamp(AV.step, 0, sc.length - 1)], key = here.key, done = T >= here.start + here.dur - 0.05;
  const Pl = m.P[F], Pr = m.P[F + 1], Pmax = Math.max(Pl, Pr);
  if (key === "tree") notes += note(W, fx, leafY + BH + 4, "we follow this run", "down");
  if (key === "color" && pColor > 0.75 && depth[F] > 0) notes += note(W, fx, rowY(tree[anc[F][0]].row) + 2, "pays " + Lf + " for this merge", "up");
  if (key === "piles" && done) notes += note(W, fx, leafY - depth[F] * BH - 20, Lf + " wide × " + depth[F] + " high = " + Lf * depth[F], "up");
  if (key === "intervals" && done) notes += note(W, fx, ivY + 8, (Pl && Pr ? "powers " + Pl + " and " + Pr : "power " + Pmax) + ": at most " + plural(Pmax, "merge"), "down");
  if (key === "split" && done) notes += note(W, fx, ivY + 8, (hF.length === 2 ? "two halves, each " : "one half, ") + num(Lf / 2, 1) + " long", "down");
  if (key === "sieve" && done && hF.length) notes += note(W, fx, sieveY(hF[0].final) + 22, "rests on sieve " + hF[0].final + ": ticks every " + num(S.sp(hF[0].final), 3), "down");
  if (key === "bound" && done) notes += note(W, fx, leafY - dRest[F] * BH - 18, plural(depth[F], "merge") + " ≤ " + dRest[F] + " ≤ lg(" + n + "/" + Lf + ") + 2", "up");
  return { h: H - 0, html: `<g transform="translate(0,${(-liftNow).toFixed(1)})">${back}${body}${over}${notes}</g>`, scene: cur };
}

/* ---- the argument, step by step ---- */
function narration(k) {
  const S = AV.S, m = ST.m, { n, Ls, depth, M, nH, P, dBound } = m, sc = S.scenes[k], F = AV.focus, L = Ls[F], d = depth[F];
  const our = "the run of length <span class=\"hot\">" + L + "</span>", Pl = P[F], Pr = P[F + 1], Pmax = Math.max(Pl, Pr);
  const look = s => '<p class="look">' + s + "</p>";
  const sum = xs => xs.length > 12 ? "…" : xs.join(" + ");
  switch (sc.key) {
    case "tree": return ["The merge tree",
      "<p>Powersort merges the " + plural(Ls.length, "run") + " at the bottom into one sorted run. Each bar is the result of one merge. Read the picture from the bottom up: runs are merged into longer and longer runs.</p>" +
      look("The text follows one run through the proof: " + our + ", marked in yellow. Pick another one above the picture if you like.")];
    case "color": return ["What a merge costs",
      "<p>A merge costs as much as its result is long: one step per element. Split that cost among the runs that it joins. Every run pays its own length, shown in its color.</p>" +
      look(d ? "Our run pays <b>" + L + "</b> in each of the <b>" + plural(d, "merge") + "</b> above it." : "Our run is the only one: nothing is merged and nothing is paid.")];
    case "piles": return ["The cost as piles",
      "<p>Let every payment fall down onto the run that makes it. Over each run a pile appears: as wide as the run, and as high as the number of merges the run takes part in.</p>" +
      "<p>The merge cost is the total area: " + sum(Ls.map((x, i) => x + "×" + depth[i])) + " = <b>" + M + "</b>.</p>" +
      look("Our pile: " + L + " wide and " + d + " high. To bound the cost we must show that <b>wide piles stay low</b>.")];
    case "intervals": return ["Powers",
      "<p>Now Powersort’s rule comes in. For every boundary between two runs, take the stretch from the middle of the run on its left to the middle of the run on its right (blue). " +
      "Powersort gives each boundary a whole number, its <b>power</b>, written above its stretch. The sieves in the next steps show where the numbers come from.</p>" +
      "<p>What we need: <b>a run is never merged more often than the larger power next to it.</b></p>" +
      look("Our run has " + (Pl && Pr ? "powers <b>" + Pl + "</b> and <b>" + Pr + "</b> next to it" : "power <b>" + Pmax + "</b> next to it") + ", so at most " + plural(Pmax, "merge") + ". Its pile has height " + d + ".") +
      "<details><summary>why is that?</summary><p>Powersort merges across large powers first, and the merges that one run takes part in all have different powers. " +
      "So the run’s first merge, which is across one of its own two boundaries, has the largest power of them all, and powers are whole numbers starting at 1. With largest power " + Pmax + " there is room for at most " + plural(Pmax, "merge") + ".</p></details>"];
    case "split": return ["Each stretch contains two half runs",
      "<p>A stretch starts in the middle of one run and ends in the middle of the next. So it consists of the right half of the first run and the left half of the second. Cut every stretch at the boundary into these two halves.</p>" +
      look("Our run of length " + L + " owns " + (Pl && Pr ? "two halves" : "one half") + " of length <b>" + num(L / 2, 1) + "</b>.") +
      "<p>From now on we only watch the halves. Whatever catches a half also catches the whole stretch it was cut from.</p>"];
    case "sieve": {
      const mine = dBound[F], sp = S.sp(mine);
      return ["Sieves: the worst placement",
        "<p>Sieve <b>d</b> has a tick at every multiple of <b>n/2<sup>d</sup></b>. The power of a boundary is the number of the first sieve with a tick inside its stretch.</p>" +
        "<p><b>For each half, assume the worst possible placement:</b> all sieves are shaken at once, so every half tries every placement and falls as soon as it fits between two ticks. " +
        "Once nothing falls any more, each half is caught wherever it lies.</p>" +
        look("Our halves are <b>" + num(L / 2, 1) + "</b> long. They rest on sieve <b>" + mine + "</b>, whose ticks are " + num(sp, 3) + " apart.")];
    }
    case "bound": {
      const tot = Ls.reduce((t, x, i) => t + x * dBound[i], 0);
      return ["The bound",
        "<p>A half of a run of length <b>L</b> is caught by the first sieve whose ticks are at most L/2 apart. Counting sieves, that number is at most <b>lg(n/L) + 2</b>. " +
        "Both stretches next to the run are caught there or earlier, so both powers are at most that number, and so is the height of the pile (step 4): the dashed boxes.</p>" +
        look("Our run: " + plural(d, "merge") + " ≤ " + dBound[F] + " ≤ lg(" + n + "/" + L + ") + 2 = " + num(Math.log2(n / L) + 2) + ".") +
        "<p>Adding up all runs: piles <b>" + M + "</b> ≤ dashed boxes <b>" + tot + "</b> ≤ <b>n(H + 2) = " + num(nH + 2 * n, 1) + "</b>, the sum of L × (lg(n/L) + 2).</p>"];
    }
  }
  return ["", ""];
}

/* ---- transport ---- */
function render() {
  const S = AV.S, W = Math.max(300, Math.floor($("stage").clientWidth - 20)), out = draw(W, AV.T), sv = $("avSvg");
  sv.setAttribute("viewBox", `0 0 ${W} ${out.h}`); sv.style.width = W + "px"; sv.style.height = out.h + "px"; sv.innerHTML = out.html;
  if (AV.shown !== AV.step + "|" + AV.focus + "|" + ST.runs.join()) {
    AV.shown = AV.step + "|" + AV.focus + "|" + ST.runs.join();
    const [title, text] = narration(AV.step);
    $("nStep").textContent = "step " + (AV.step + 1) + " of " + S.scenes.length; $("nTitle").innerHTML = title; $("nText").innerHTML = text;
    const bar = $("avBar");
    if (bar.children.length !== S.scenes.length || bar.dataset.k !== ST.runs.join()) {
      bar.dataset.k = ST.runs.join();
      bar.innerHTML = S.scenes.map((s, i) => '<button data-s="' + i + '" class="' + (s.label.length > 2 ? "w" : "") + '" title="step ' + (i + 1) + '">' + s.label + "</button>").join("");
      bar.querySelectorAll("button").forEach(b => b.onclick = () => go(+b.dataset.s, false));
    }
    bar.querySelectorAll("button").forEach((b, i) => { b.classList.toggle("on", i === AV.step); b.classList.toggle("past", i < AV.step); });
    $("followChips").innerHTML = ST.m.Ls.map((L, i) => '<button data-i="' + i + '" class="' + (i === AV.focus ? "on" : "") + '" style="--c:' + col(i) + '" title="follow this run">' + L + "</button>").join("");
    $("followChips").querySelectorAll("button").forEach(b => b.onclick = () => { AV.focus = +b.dataset.i; render(); });
    $("avBack").disabled = AV.step === 0; $("avNext").disabled = AV.step === S.scenes.length - 1;
  }
}
function go(k, animate) {
  const S = AV.S; k = clamp(k, 0, S.scenes.length - 1);
  const sc = S.scenes[k], end = sc.start + sc.dur - 1e-3;
  cancelAnimationFrame(AV.raf); AV.step = k;
  if (animate !== null) { const tr = $("tour").getBoundingClientRect(); if (tr.top < 60 || tr.top > window.innerHeight * 0.45) window.scrollTo({ top: window.scrollY + tr.top - 110, behavior: "smooth" }); }
  if (!animate || matchMedia("(prefers-reduced-motion: reduce)").matches) { AV.T = end; render(); return; }
  AV.T = sc.start; let last = performance.now();
  const tick = now => { AV.T = Math.min(end, AV.T + (now - last) / 1000 * AV.speed * (sc.rate || 1)); last = now; render(); if (AV.T < end) AV.raf = requestAnimationFrame(tick); };
  render(); AV.raf = requestAnimationFrame(tick);
}

/* ---- input, address, layout ---- */
const PRESETS = [
  { key: "example", name: "talk example", runs: [5, 3, 3, 14, 1, 2] },
  { key: "showcase", name: "showcase example", runs: [7, 3, 1, 1, 6, 16, 6, 1, 3, 6] },
  { key: "doubling", name: "doubling lengths", runs: [1, 2, 4, 8, 16, 32] },
  { key: "equal", name: "eight equal runs", runs: [4, 4, 4, 4, 4, 4, 4, 4] },
  { key: "giant", name: "one giant, many tiny", runs: [1, 1, 1, 40, 1, 1, 1, 1] },
  { key: "custom", name: "(your own runs)" }
];
function setRuns(runs, preset) {
  ST.runs = runs.slice(); ST.m = psModel(ST.runs);
  AV.focus = ST.runs.indexOf(Math.max(...ST.runs));
  setup();
  $("runsIn").value = ST.runs.join(" "); $("runsErr").textContent = ""; $("presetSel").value = preset || "custom";
  try { history.replaceState(null, "", "#runs=" + ST.runs.join(",")); } catch (_) {}
  $("original").hash = ST.m.n <= 256 ? "runs=" + ST.runs.join(",") : "";      /* the original takes the same runs, up to 256 elements */
  go(0, null);
}
function init() {
  $("presetSel").innerHTML = PRESETS.map(p => '<option value="' + p.key + '">' + p.name + (p.runs ? ": " + p.runs.join(" ") : "") + "</option>").join("");
  $("presetSel").onchange = () => { const p = PRESETS.find(q => q.key === $("presetSel").value); if (p && p.runs) setRuns(p.runs, p.key); };
  const apply = () => { const r = parseRuns($("runsIn").value); if (r.err) { $("runsErr").textContent = r.err; return; }
    if (r.runs.reduce((a, b) => a + b, 0) > 400 || r.runs.length > 24) { $("runsErr").textContent = "For this animation, at most 24 runs and 400 elements, please."; return; } setRuns(r.runs, "custom"); };
  $("runsSet").onclick = apply;
  $("runsIn").addEventListener("keydown", e => { if (e.key === "Enter") apply(); });
  $("avNext").onclick = () => go(AV.step + 1, true);
  $("avBack").onclick = () => go(AV.step - 1, false);
  $("avReplay").onclick = () => go(AV.step, true);
  $("avSpeed").onchange = () => { AV.speed = +$("avSpeed").value; };
  document.addEventListener("keydown", e => {
    if (/^(INPUT|SELECT|TEXTAREA)$/.test(e.target.tagName)) return;
    if (e.key === "ArrowRight" || e.key === " ") { e.preventDefault(); go(AV.step + 1, true); }
    if (e.key === "ArrowLeft") { e.preventDefault(); go(AV.step - 1, false); }
  });
  const sv = $("avSvg");
  sv.addEventListener("click", e => {
    const G = AV.geo, m = ST.m, k = (e.clientX - sv.getBoundingClientRect().left - G.padL) / G.u;
    const i = k < 0 || k >= m.n ? -1 : m.s.findIndex((a, j) => k >= a && k < a + m.Ls[j]);
    if (i >= 0 && i !== AV.focus) { AV.focus = i; render(); }
  });
  sv.style.cursor = "pointer";
  const sp = $("split");
  sp.addEventListener("pointerdown", e => {
    const start = e.clientX, w0 = $("narr").getBoundingClientRect().width; sp.setPointerCapture(e.pointerId); sp.classList.add("drag"); e.preventDefault();
    const move = ev => $("tour").style.setProperty("--narrw", clamp(w0 + ev.clientX - start, 240, 640) + "px");
    const up = () => { sp.classList.remove("drag"); sp.removeEventListener("pointermove", move); sp.removeEventListener("pointerup", up); sp.removeEventListener("pointercancel", up); };
    sp.addEventListener("pointermove", move); sp.addEventListener("pointerup", up); sp.addEventListener("pointercancel", up);
  });
  sp.addEventListener("keydown", e => { if (e.key !== "ArrowLeft" && e.key !== "ArrowRight") return; e.preventDefault(); e.stopPropagation();
    $("tour").style.setProperty("--narrw", clamp($("narr").getBoundingClientRect().width + (e.key === "ArrowRight" ? 24 : -24), 240, 640) + "px"); });
  const mh = /runs=([\d,]+)/.exec(location.hash), r = mh && parseRuns(mh[1]);
  if (r && r.runs && r.runs.length <= 24 && r.runs.reduce((a, b) => a + b, 0) <= 400) { const p = PRESETS.find(q => q.runs && q.runs.join() === r.runs.join()); setRuns(r.runs, p ? p.key : "custom"); }
  else setRuns(PRESETS[0].runs, "example");
  let rz = 0; new ResizeObserver(() => { cancelAnimationFrame(rz); rz = requestAnimationFrame(render); }).observe($("stage"));
  document.fonts && document.fonts.ready && document.fonts.ready.then(render);
}
init();
