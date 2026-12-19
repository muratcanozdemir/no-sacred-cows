// The models of site/avicenna/Explorer.lean, searched again for the page.
// Wrapped so that no name clashes with one of the browser's, such as `top`.
(() => {
const T = [0, 1, 2];
const MODELS = [...Array(512).keys()];
const c = (m, y, x) => (m >> (3 * y + x)) & 1;
const possible = (m, x) => T.some(y => c(m, y, x));
const chain = (m, y, x) =>
  c(m, y, x) || T.some(a => c(m, y, a) && c(m, a, x)) || T.some(a => T.some(b => c(m, y, a) && c(m, a, b) && c(m, b, x)));
const necessary = m => T.filter(x => !possible(m, x)).length;
const PREMISES = [
  ["Nothing causes itself", m => T.every(x => !c(m, x, x))],
  ["One thing causes all the possible things", m => !T.some(x => possible(m, x)) || T.some(y => T.every(x => !possible(m, x) || c(m, y, x)))],
  ["Causes never run in a circle", m => T.every(x => !chain(m, x, x))],
];
const CONCLUSIONS = [
  ["Something is necessary in itself.", m => necessary(m) >= 1],
  ["Just one thing is.", m => necessary(m) === 1],
];

function answer(on) {
  const ms = MODELS.filter(m => PREMISES.every((p, i) => !on[i] || p[1](m)));
  return CONCLUSIONS.map(c => (!ms.length ? "x" : ms.every(c[1]) ? "1" : "0")).join("");
}

if (typeof module !== "undefined") module.exports = { answer, size: PREMISES.length };
if (typeof document !== "undefined") premisesLab(PREMISES.map(p => p[0]), CONCLUSIONS.map(c => c[0]), answer);
})();
