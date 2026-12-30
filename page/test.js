#!/usr/bin/env node
/* Opens both pages in browsers and tries everything.  Run `python3 page/build.py` first.
     npm install --no-save playwright && npx playwright install
     node page/test.js                   in Chromium, Firefox and WebKit
     node page/test.js firefox           in some of them
     PAGE=https://… node page/test.js    another address than dist/index.html                                    */
const path = require("path"), playwright = require("playwright");
const PAGE = process.env.PAGE || "file://" + path.join(__dirname, "..", "dist", "index.html");
const LECTURE = new URL("lecture.html", PAGE).href;
const BROWSERS = process.argv.length > 2 ? process.argv.slice(2) : ["chromium", "firefox", "webkit"];
let failed = 0;

/* the page itself: links, pictograms, the counter */
const STATIC = () => {
  const ids = [...document.querySelectorAll('[id]')].map(e => e.id), dup = ids.filter((x, i) => ids.indexOf(x) !== i);
  const dead = [...document.querySelectorAll('a[href^="#"]')].map(a => decodeURIComponent(a.getAttribute('href').slice(1))).filter(h => !document.getElementById(h));
  const uses = [...document.querySelectorAll('use')].map(u => u.getAttribute('href').slice(1)).filter(h => !document.getElementById(h));
  const text = [...document.querySelectorAll('main p, main h1, main h2, main h3, main .formula-box, main .qed')].filter(e => !e.closest('.lx') && !e.closest('details')).map(e => e.closest('.formula-box') && !e.matches('.formula-box') ? '' : e.textContent).join(' ');
  return { dup, dead: [...new Set(dead)], uses, words: text.split(/\s+/).filter(Boolean).length, goat: !!document.querySelector('script[data-goatcounter]'), ex: Object.keys(EXF).filter(k => !document.querySelector('.ex[data-ex="' + k + '"]')) };
};
/* every input, every step, every state; the pointer everywhere; the sliding run for every length and depth of the box */
const SWEEP = async () => {
  const out = [], hs = {}, sz = () => ['f1svg','f2svg','f3asvg','f3bsvg','f4svg','f6svg'].map(i => document.getElementById(i).style.height).join(' ') + ' | ' + ['f1cap','f2cap','f3bcap','f4cap','f6cap'].map(i => document.getElementById(i).offsetHeight).join(' ');
  const inputs = PRESETS.filter(p => p.runs).map(p => p.runs).concat([[7], [1], [1, 1], [1, 2, 1], Array(40).fill(1), Array(40).fill(0).map((_, i) => 1 + (i * 7) % 13), [500, 3, 2, 400, 95], [1, 1000]]);
  for (const r of inputs) {
    setRuns(r, 'custom'); const h0 = sz();
    for (let k = 0; k < ST.m.trace.length; k++) { f6set(k); if (sz() !== h0) out.push('height changes in step ' + k + ' of ' + r); }
    for (const st of [0, 1, 2]) { f2go(st, true); if (sz() !== h0) out.push('height changes in state ' + st + ' of ' + r); }
    for (let i = 0; i < r.length; i++) { climb(i); FB.k = 99; figB.paint(true); }
    for (const [id, F, f] of [['f1svg', F1, fig1], ['f2svg', F2, fig2]]) { const b = document.getElementById(id).getBoundingClientRect(); for (let x = 0; x < b.width; x += 23) for (let y = 0; y < b.height; y += 17) F.point(x, y); F.leave(); }
    if (/NaN|undefined|Infinity/.test(document.getElementById('main').innerHTML.replace(/<pre[^]*?<\/pre>/g, ''))) out.push('NaN in ' + r);
    if (/outside its box/.test(document.getElementById('f1cap').textContent) && /report/.test(document.getElementById('f1cap').textContent)) out.push('slab outside: ' + r);
  }
  for (let L = 2; L <= 48; L++) for (const e of [0, 1, 2]) { F4.L = L; F4.extra = e; f4clear(); f4mark(0, 1); fig4.paint(true); const bad = F4.trail.includes(2), pow = Math.abs(Math.log2(64 / L) % 1) < 1e-9;
    if (e === 2 && bad || e === 1 && bad === pow) out.push('box + ' + e + ' for L = ' + L + ': ' + bad); }
  F4.L = 14; F4.extra = 2; f4clear(); fig4.paint(true); setRuns(PRESETS[0].runs, 'example');
  return out;
};
/* the claim itself, for many random inputs */
const RANDOM = () => { let bad = 0, bound = 0, stack = 0, N = 20000;
  for (let q = 0; q < N; q++) { const r = 2 + Math.floor(Math.random() * 12), n = r + Math.floor(Math.random() * 90), m = psModel(randomRuns(n, r));
    if (m.Ls.length !== r || m.n !== n || m.Ls.some(x => x < 1)) bad++;
    m.leafId.forEach((_, i) => { const lv = m.anc[i].map(id => m.nodes[id].P); if (lv.some(p => p > m.lg[i] + 2 + 1e-9) || lv.some((p, k) => k && p >= lv[k - 1])) bad++; });
    if (m.M > m.nH + 2 * m.n + 1e-9 || m.M < m.nH - 1e-9) bound++; if (m.maxStack > m.stackBound) stack++; }
  return { N, bad, bound, stack }; };
const TOO_WIDE = () => [...document.querySelectorAll('main *')].filter(e => { if (e.closest('pre, svg, .ext, .lcode, .ex, .ltip')) return false; const r = e.getBoundingClientRect(); return r.width > 0 && r.right > innerWidth + 1; }).slice(0, 5).map(e => e.tagName + '.' + e.className);

/* the animation for lectures: every input, every step, every run to follow */
const LECTURE_SWEEP = () => {
  const out = [];
  for (const r of PRESETS.filter(p => p.runs).map(p => p.runs).concat([[7], [1, 1], [1, 2, 1], Array(30).fill(3), [500, 3, 2, 400, 95], [1, 1000]])) {
    setRuns(r, "custom"); const h = document.getElementById("avSvg").style.height;
    for (let k = 0; k < AV.S.scenes.length; k++) for (let i = 0; i < Math.min(r.length, 7); i++) {
      AV.focus = i; AV.shown = ""; go(k, null);
      if (document.getElementById("avSvg").style.height !== h) out.push("height changes in step " + k + " of " + r);
      if (/NaN|undefined|Infinity/.test(document.getElementById("main").innerHTML)) out.push("NaN in step " + k + " of " + r);
    }
    if (ST.m.depth.some((d, i) => d > ST.m.dBound[i])) out.push("pile too high: " + r);
  }
  setRuns(PRESETS[0].runs, "example"); return out;
};

async function test(name) {
  const browser = await playwright[name].launch(), J = JSON.stringify;
  const check = (ok, what) => { if (!ok) failed++; if (!ok || process.env.VERBOSE) console.log((ok ? "  ok    " : "  FAIL  ") + what); };
  const open = async (width, height, more) => {
    const page = await (await browser.newContext({ viewport: { width, height }, ...more })).newPage(), errors = [];
    page.on("pageerror", e => errors.push(String(e)));
    page.on("console", m => { if (m.type() === "error" && !/ERR_|Failed to load|gc\.zgo\.at|fonts\.g/.test(m.text())) errors.push(m.text()); });
    await page.goto(PAGE); await page.waitForTimeout(700); return [page, errors];
  };
  let [page, errors] = await open(1280, 900);
  const height = id => page.evaluate(i => document.getElementById(i).style.height, id), show = id => page.evaluate(i => document.getElementById(i).scrollIntoView({ block: "center", behavior: "instant" }), id);
  const s = await page.evaluate(STATIC);
  check(!s.dup.length, "every id is used once " + J(s.dup)); check(!s.dead.length, "no link goes nowhere " + J(s.dead)); check(!s.uses.length, "all pictograms are there " + J(s.uses));
  check(s.goat, "the visitor counter is there"); check(!s.ex.length, "every example value has its place " + J(s.ex));
  const sweep = await page.evaluate(SWEEP); check(!sweep.length, "all inputs, steps and states; nothing changes its height " + J(sweep.slice(0, 4)));
  const r = await page.evaluate(RANDOM); check(r.bad + r.bound + r.stack === 0, "random inputs: every slab in its box, one per level, both guarantees " + J(r));
  /* dragging the boundary between two runs, in both pictures that allow it */
  for (const [id, F] of [["f1svg", "F1"], ["f2svg", "F2"]]) {
    await show(id); await page.waitForTimeout(200); const h = await height(id);
    const [x, y] = await page.evaluate(`(() => { const r = ${F}.G, b = document.getElementById("${id}").getBoundingClientRect(); return [b.left + r.X(ST.m.s[3]), b.top + r.yR + r.hR / 2]; })()`);
    await page.mouse.move(x, y); await page.mouse.down(); await page.mouse.move(x + 90, y, { steps: 8 }); await page.mouse.move(x + 160, y + 40, { steps: 8 }); await page.mouse.up();
    const runs = await page.evaluate("ST.runs"); check(runs.reduce((a, b) => a + b, 0) === 28 && runs.join() !== "5,3,3,14,1,2", `dragging in ${id} gives ${runs}`);
    check(h === await height(id), id + " keeps its height"); await page.evaluate("setRuns(PRESETS[0].runs, 'example')");
  }
  await show("f1svg"); await page.click("#runsShake"); await page.waitForTimeout(14500);
  check(J(await page.evaluate("[F1.tried, F1.shaking, F1.m === null, ST.runs.join()]")) === '[12,0,true,"5,3,3,14,1,2"]', "shake tries 12 inputs and comes back");
  await page.click("#pm-tie a"); await page.waitForTimeout(1200);
  check(await page.evaluate("(() => { const r = document.getElementById('L-no_tie').getBoundingClientRect(); return r.height > 0 && r.top >= 0 && r.bottom <= innerHeight; })()"), "a link in the map of the proof opens its panel");
  await page.goBack();
  await page.fill("#runsIn", "4 x"); await page.click("#runsSet"); check(await page.innerText("#runsErr"), "wrong input is reported");
  await page.fill("#runsIn", "9 9 9"); await page.click("#runsSet"); check(await page.evaluate("ST.runs.join()") === "9,9,9", "typed input is used");
  await page.click("#f6play"); await page.waitForTimeout(3400); check(await page.evaluate("F6.k") >= 2, "play goes on by itself");
  for (const width of [1280, 820, 390]) {
    await page.setViewportSize({ width, height: 900 }); await page.evaluate("document.querySelectorAll('details').forEach(d => d.open = true)"); await page.waitForTimeout(500);
    const over = await page.evaluate("document.documentElement.scrollWidth - innerWidth"); check(over <= 0, `${width} pixels, all panels open: nothing sticks out (${over}) ` + (over > 0 ? J(await page.evaluate(TOO_WIDE)) : ""));
  }
  check(!errors.length, "no script errors " + J(errors.slice(0, 3)));
  [page, errors] = await open(1100, 900, { reducedMotion: "reduce" });
  check(J(await page.evaluate("[F2.st, FB.k > 3, F1.intro, F4.raf, FA.timer]")) === "[2,true,false,0,0]" && !errors.length, "without animations: all pictures are finished " + J(errors.slice(0, 2)));
  [page, errors] = await open(390, 844, { hasTouch: true, ...(name === "firefox" ? {} : { isMobile: true }) });
  check(await page.evaluate("document.documentElement.scrollWidth - innerWidth") <= 0 && !errors.length, "phone: nothing sticks out, no errors " + J(errors.slice(0, 2)));
  /* addresses of parts of the page: the part is where it should be, although the pictures above are drawn later */
  for (const width of [1280, 390]) {
    const wrong = [];
    for (const id of ["rule", "why", "stack", "lean", "lean-inv", "L-no_tie"]) {
      const p = await (await browser.newContext({ viewport: { width, height: 844 } })).newPage(); await p.goto(PAGE + "#" + id); await p.waitForTimeout(1500);
      const top = await p.evaluate(i => { const e = document.getElementById(i), r = e.getBoundingClientRect(); return r.height > 0 ? Math.round(e.matches(".ld") ? Math.abs(r.top + r.height / 2 - innerHeight / 2) : r.top) : -1; }, id);
      if (top < 0 || top > 130) wrong.push(id + " " + top); await p.context().close();
    }
    check(!wrong.length, `${width} pixels: links to parts of the page arrive there ` + J(wrong));
  }
  /* the animation for lectures */
  page = await (await browser.newContext({ viewport: { width: 1280, height: 900 } })).newPage(); errors = []; page.on("pageerror", e => errors.push(String(e)));
  await page.goto(LECTURE); await page.waitForTimeout(500);
  const l = await page.evaluate(() => ({ goat: !!document.querySelector("script[data-goatcounter]"), back: !!document.querySelector('a[href="index.html"]'), original: document.getElementById("original").href.endsWith("/merge-cost-bound#runs=5,3,3,14,1,2") }));
  check(l.goat && l.back && l.original, "lecture: the visitor counter, the way back, and the original with the same runs are there " + J(l));
  const lec = await page.evaluate(LECTURE_SWEEP); check(!lec.length, "lecture: all inputs and steps, nothing changes its height " + J(lec.slice(0, 4)));
  await page.selectOption("#avSpeed", "2"); await page.evaluate("go(5, null)"); await page.click("#avReplay"); await page.waitForTimeout(1500);
  const t = await page.evaluate("[AV.T > AV.S.scenes[5].start + 1, AV.step]"); check(t[0] && t[1] === 5, "lecture: the sieves move " + J(t));
  await page.click("#avNext"); check(await page.evaluate("AV.step") === 6 && await page.isDisabled("#avNext"), "lecture: the last step");
  for (const width of [1280, 820, 390]) { await page.setViewportSize({ width, height: 900 }); await page.waitForTimeout(300);
    const over = await page.evaluate("document.documentElement.scrollWidth - innerWidth"); check(over <= 0, `lecture: ${width} pixels, nothing sticks out (${over})`); }
  check(!errors.length, "lecture: no script errors " + J(errors.slice(0, 3)));
  await browser.close();
}

(async () => {
  for (const name of BROWSERS) { const before = failed; await test(name); console.log(`${name}: ${failed === before ? "everything works" : failed - before + " problems"}`); }
  process.exit(failed ? 1 : 0);
})().catch(e => { console.error(e); process.exit(1); });
