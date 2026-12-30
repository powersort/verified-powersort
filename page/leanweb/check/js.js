const fs = require('fs');
const src = fs.readFileSync(__dirname + '/../../src/model.js','utf8').replace(/if \(typeof module[^\n]*\n?/,'') + fs.readFileSync(__dirname + '/../../src/lean.js','utf8');
const clamp = (x,a,b)=>Math.max(a,Math.min(b,x));
const api = new Function('clamp', src + '; return { psModel, leanValues, natLog2, EXF, leanStepHtml };')(clamp);
const inputs = JSON.parse(fs.readFileSync(__dirname + '/inputs.json','utf8'));
const out = [];
for (const Ls of inputs) {
  const m = api.psModel(Ls), V = api.leanValues(m);
  out.push('== [' + Ls.join(', ') + ']');
  out.push('T ' + V.term(m.root)); out.push('M ' + m.M); out.push('B ' + V.area); out.push('COL ' + V.list(V.Ls.map((_, i) => '(' + V.Ls[i] + ', ' + V.list(V.levels(i)) + ')'))); out.push('LG ' + (api.natLog2(V.n) + 1));
  V.states.forEach((σ, k) => { out.push('S ' + k + ' ' + V.stateStr(σ)); out.push('TR ' + k + ' ' + V.finishStr(σ));
    out.push('SZ ' + k + ' ' + σ.s + ' ' + (σ.stack.length ? σ.stack[σ.stack.length-1].P : 0) + ' ' + σ.stack.length); });
  out.push('BP ' + V.list(V.P.slice(1, V.r))); out.push('PL ' + V.list(V.P.slice(1, V.r))); out.push('MID ' + V.list(V.A));
  for (let p = 0; p < 6; p++) out.push('C ' + p + ' ' + V.list(V.A.map(a => V.poles(p, a))));
  out.push('BOX ' + V.list(V.Ls.map(V.box)));
  // every example function must run without throwing; step boxes too
  for (const k in api.EXF) api.EXF[k](V);
  for (let k = 0; k < m.trace.length; k++) api.leanStepHtml(V, k);
}
fs.writeFileSync(__dirname + '/js.out', out.join('\n') + '\n');
