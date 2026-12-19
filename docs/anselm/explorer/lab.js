// The models of site/anselm/Explorer.lean, searched again for the page.
// Wrapped so that no name clashes with one of the browser's, such as `top`.
(() => {
const T = [0, 1];
const bit = (n, i) => (n >> i) & 1;
const MODELS = [];
for (let g = 0; g < 16; g++) for (let e = 0; e < 4; e++) for (let k = 0; k < 4; k++) MODELS.push({ g, e, k });
const gr = (m, y, x) => bit(m.g, 2 * y + x);
const top = (m, x) => T.every(y => !gr(m, y, x));
const best = (m, x) => bit(m.k, x) && T.every(y => !bit(m.k, y) || !gr(m, y, x));
const PREMISES = [
  ["Something is such that nothing greater can be conceived", m => T.some(x => top(m, x))],
  ["Such a thing, if unreal, could be surpassed", m => T.every(x => !top(m, x) || bit(m.e, x) || T.some(y => gr(m, y, x)))],
  ["Some island is surpassed by no island", m => T.some(x => best(m, x))],
  ["Such an island, if unreal, could be surpassed", m => T.every(x => !best(m, x) || bit(m.e, x) || T.some(y => gr(m, y, x)))],
  ["Whatever surpasses an island is an island", m => T.every(x => !bit(m.k, x) || T.every(y => !gr(m, y, x) || bit(m.k, y)))],
];
const CONCLUSIONS = [
  ["The being than which nothing greater can be conceived exists.", m => T.some(x => top(m, x) && bit(m.e, x))],
  ["The lost island exists.", m => T.some(x => best(m, x) && bit(m.e, x))],
];

function answer(on) {
  const ms = MODELS.filter(m => PREMISES.every((p, i) => !on[i] || p[1](m)));
  return CONCLUSIONS.map(c => (!ms.length ? "x" : ms.every(c[1]) ? "1" : "0")).join("");
}

if (typeof module !== "undefined") module.exports = { answer, size: PREMISES.length };
if (typeof document !== "undefined") premisesLab(PREMISES.map(p => p[0]), CONCLUSIONS.map(c => c[0]), answer);
})();
