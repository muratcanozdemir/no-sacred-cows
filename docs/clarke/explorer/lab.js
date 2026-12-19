// The models of site/clarke/Explorer.lean, searched again for the page.
// Wrapped so that no name clashes with one of the browser's, such as `top`.
(() => {
const T = [0, 1];
const bit = (n, i) => (n >> i) & 1;
const MODELS = [];
for (let d = 0; d < 16; d++) for (let e = 0; e < 16; e++) MODELS.push({ d, e });
const dep = (m, y, x) => bit(m.d, 2 * y + x);
const ex = (m, x, w) => bit(m.e, 2 * x + w);
const indep = (m, x) => T.every(y => !dep(m, y, x));
const nec = (m, x) => T.every(w => ex(m, x, w));
const PREMISES = [
  ["The dependent beings together depend on an independent one", m => T.every(x => indep(m, x)) || T.some(g => indep(m, g) && T.every(x => indep(m, x) || dep(m, g, x)))],
  ["What depends on nothing exists necessarily", m => T.every(x => nec(m, x) || T.some(y => dep(m, y, x)))],
  ["Two independent beings could exist apart", m => T.every(x => T.every(y => x === y || !indep(m, x) || !indep(m, y) || T.some(w => ex(m, x, w) && !ex(m, y, w))))],
  ["In every world something exists", m => T.every(w => T.some(x => ex(m, x, w)))],
];
const CONCLUSIONS = [
  ["There is an independent being.", m => T.some(x => indep(m, x))],
  ["There is at most one.", m => T.filter(x => indep(m, x)).length <= 1],
  ["Some being exists necessarily.", m => T.some(x => nec(m, x))],
];

function answer(on) {
  const ms = MODELS.filter(m => PREMISES.every((p, i) => !on[i] || p[1](m)));
  return CONCLUSIONS.map(c => (!ms.length ? "x" : ms.every(c[1]) ? "1" : "0")).join("");
}

if (typeof module !== "undefined") module.exports = { answer, size: PREMISES.length };
if (typeof document !== "undefined") premisesLab(PREMISES.map(p => p[0]), CONCLUSIONS.map(c => c[0]), answer);
})();
