// The models of site/godel/Explorer.lean, searched again for the page.
// Wrapped so that no name clashes with one of the browser's, such as `top`.
(() => {
const range0 = n => [...Array(n).keys()];
const MODELS = [...range0(4).map(p => ({ n: 1, p })), ...range0(16).map(p => ({ n: 2, p }))];
const props = m => range0(2 ** m.n);
const worlds = m => range0(m.n);
const pos = (m, f) => (m.p >> f) & 1;
const has = (f, w) => (f >> w) & 1;
const entails = (m, f, g) => worlds(m).every(v => !has(f, v) || has(g, v));
const godlike = (m, w) => props(m).every(f => !pos(m, f) || has(f, w));
const godProp = m => worlds(m).reduce((a, w) => (godlike(m, w) ? a + 2 ** w : a), 0);
const ess = (m, had, f, w) => (!had || has(f, w)) && props(m).every(g => !has(g, w) || entails(m, f, g));
const ne = (m, had, w) => props(m).every(f => !ess(m, had, f, w) || worlds(m).every(v => has(f, v)));
const neProp = (m, had) => worlds(m).reduce((a, w) => (ne(m, had, w) ? a + 2 ** w : a), 0);
const PREMISES = [
  ["1: of a property and its negation exactly one is positive", m => props(m).every(f => !!pos(m, 2 ** m.n - 1 - f) === !pos(m, f))],
  ["2: what a positive property entails is positive", m => props(m).every(f => props(m).every(g => !pos(m, f) || !entails(m, f, g) || pos(m, g)))],
  ["3: being Godlike is positive", m => !!pos(m, godProp(m))],
  ["5: necessary existence is positive (Scott)", m => !!pos(m, neProp(m, true))],
  ["5: the same with the manuscript's essence", m => !!pos(m, neProp(m, false))],
  ["Something could have been otherwise", m => m.n === 2],
];
const CONCLUSIONS = [["Necessarily something is Godlike.", m => worlds(m).every(w => godlike(m, w))]];

function answer(on) {
  const ms = MODELS.filter(m => PREMISES.every((p, i) => !on[i] || p[1](m)));
  return CONCLUSIONS.map(c => (!ms.length ? "x" : ms.every(c[1]) ? "1" : "0")).join("");
}

if (typeof module !== "undefined") module.exports = { answer, size: PREMISES.length };
if (typeof document !== "undefined") premisesLab(PREMISES.map(p => p[0]), CONCLUSIONS.map(c => c[0]), answer);
})();
