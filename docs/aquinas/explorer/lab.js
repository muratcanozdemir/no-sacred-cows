// The models of site/aquinas/Explorer.lean, searched again for the page.
// Wrapped so that no name clashes with one of the browser's, such as `top`.
(() => {
const T = [0, 1, 2];
const MODELS = [...Array(512).keys()];
const c = (m, y, x) => (m >> (3 * y + x)) & 1;
const moved = (m, x) => T.some(y => c(m, y, x));
const chain = (m, y, x) =>
  c(m, y, x) || T.some(a => c(m, y, a) && c(m, a, x)) || T.some(a => T.some(b => c(m, y, a) && c(m, a, b) && c(m, b, x)));
const first = m => T.filter(x => !moved(m, x) && T.some(y => c(m, x, y))).length;
const PREMISES = [
  ["Something is moved", m => T.some(x => moved(m, x))],
  ["Nothing moves itself", m => T.every(x => !c(m, x, x))],
  ["Movers never run in a circle", m => T.every(x => !chain(m, x, x))],
  ["Any two things share a source of motion", m => T.every(a => T.every(b => T.some(z => (z === a || chain(m, z, a)) && (z === b || chain(m, z, b)))))],
];
const CONCLUSIONS = [
  ["There is an unmoved mover.", m => first(m) >= 1],
  ["There is exactly one.", m => first(m) === 1],
];

function answer(on) {
  const ms = MODELS.filter(m => PREMISES.every((p, i) => !on[i] || p[1](m)));
  return CONCLUSIONS.map(c => (!ms.length ? "x" : ms.every(c[1]) ? "1" : "0")).join("");
}

if (typeof module !== "undefined") module.exports = { answer, size: PREMISES.length };
if (typeof document !== "undefined") premisesLab(PREMISES.map(p => p[0]), CONCLUSIONS.map(c => c[0]), answer);
})();
