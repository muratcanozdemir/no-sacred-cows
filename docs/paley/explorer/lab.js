// The models of site/paley/Explorer.lean, searched again for the page.
// Wrapped so that no name clashes with one of the browser's, such as `top`.
(() => {
const T = [0, 1];
const bit = (n, i) => (n >> i) & 1;
const MODELS = [];
for (let f = 0; f < 4; f++) for (let i = 0; i < 4; i++) for (let k = 0; k < 16; k++) MODELS.push({ f, i, k });
const by = (m, y, x) => bit(m.i, y) && bit(m.k, 2 * y + x);
const PREMISES = [
  ["Something shows contrivance", m => T.some(x => bit(m.f, x))],
  ["Every contrivance had an intelligent contriver", m => T.every(x => !bit(m.f, x) || T.some(y => by(m, y, x)))],
  ["Every intelligent being shows contrivance", m => T.every(y => !bit(m.i, y) || bit(m.f, y))],
  ["Contrivers never run in a circle", m => T.every(x => !by(m, x, x) && T.every(y => !by(m, x, y) || !by(m, y, x)))],
];
const CONCLUSIONS = [
  ["Something was contrived by a being that is not itself contrived.", m => T.some(y => !bit(m.f, y) && T.some(x => bit(m.f, x) && by(m, y, x)))],
  ["One being contrived every contrivance.", m => T.some(y => T.every(x => !bit(m.f, x) || by(m, y, x)))],
];

function answer(on) {
  const ms = MODELS.filter(m => PREMISES.every((p, i) => !on[i] || p[1](m)));
  return CONCLUSIONS.map(c => (!ms.length ? "x" : ms.every(c[1]) ? "1" : "0")).join("");
}

if (typeof module !== "undefined") module.exports = { answer, size: PREMISES.length };
if (typeof document !== "undefined") premisesLab(PREMISES.map(p => p[0]), CONCLUSIONS.map(c => c[0]), answer);
})();
