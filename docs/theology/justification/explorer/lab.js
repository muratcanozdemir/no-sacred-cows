// The models of site/theology/justification/Explorer.lean, searched again for
// the page. Every sentence here is a yes or no, so the search is exhaustive.
(() => {
const CHOICES = [
  ["gift", "Canon 11, “to the exclusion of” inherent grace", "excluded from what makes righteous", "not given at all"],
  ["contribution", "Canon 9, what “faith alone” leaves out", "any movement in the will", "any contribution by the will"],
  ["each", "Canon 4, what is condemned", "the whole description", "each clause"],
  ["effects", "Canon 24, “righteousness” on the Lutheran side", "acceptance by God", "what grace effects"],
  ["worth", "Canon 32, “merit”", "a promised reward", "the worth of the work"],
  ["consent", "“Sin”", "whatever contradicts God", "needs consent"],
  ["more", "“Justify” in Epitome III.15", "make righteous instead of absolve", "more than absolve"],
  ["cause", "Solid Declaration III.45", "love is not a merit", "love is neither merit nor cause"],
  ["enough", "“Perfectly” keeping the law", "without sin", "enough for this life"],
  ["part", "Declaration §23", "does not say whether renewal is part", "renewal is no part"],
  ["comment", "Lutheran works and what grace effects", "§39 alone", "with the appendix comment"],
  ["accepted", "§38 and canon 24, what works preserve", "sense not said", "acceptance by God"],
  ["weakened", "Trent, chapter 1, weakened free will", "not said to be what cooperates", "is what cooperates"],
];

// doc and condemned read a model as a list of truth values
const formula = v => v[3] && v[4] && !v[5] && v[0] && v[1] && v[2];
const trent = v => !v[3] && !v[4] && v[5] && v[1] && v[2];
const declaration = c => v => v[0] && v[1] && v[2] && (!c.part || !v[5]);
const will = v => v[0] && v[1] && !v[2] && !v[3] && v[4] && !v[5] && v[6];
const growth = v => !v[0] && (!v[2] || v[0]) && (!v[3] || v[1]) && v[1];
const apology = v => !v[0] && !v[4] && v[1] && v[2];
const common = v => v[0] && !v[1] && !v[2];
const sin = c => v => (c.consent ? v[0] && v[1] : v[0]);
const both = v => v[0] && v[1];
const formulaA = v => v[0] && v[1] && v[3] && (!v[1] || !v[2]);
const declarationA = v => v[0] && v[1] && (!v[1] || !v[2]);

// [variables, what the side says, what is condemned]; the order is the claims'
const ROWS = [
  [6, () => formula, () => v => v[3]],
  [6, declaration, () => v => v[3]],
  [6, () => formula, c => v => (c.gift ? !v[2] : !v[5])],
  [6, declaration, c => v => (c.gift ? !v[2] : !v[5])],
  [7, () => will, c => v => v[0] && !v[c.contribution ? 2 : 1]],
  [7, () => will, c => v => (c.each ? !v[3] || !v[4] || v[5] || v[6] : !v[3] && !v[4] && v[5] && v[6])],
  [4, c => v => growth(v) && (!c.comment || v[3]), c => v => !v[c.effects ? 3 : 2]],
  [6, () => apology, c => v => !v[c.worth ? 4 : 1]],
  [3, () => common, sin],
  [6, () => trent, () => v => v[5]],
  [6, declaration, () => v => v[5]],
  [6, () => trent, () => v => v[4] && v[5]],
  [6, declaration, () => v => v[4] && v[5]],
  [2, () => both, c => v => (c.more ? v[1] : !v[0] && v[1])],
  [2, () => v => !v[0] && v[1], c => v => v[0] || (c.cause && v[1])],
  [2, () => v => !v[0], c => v => v[0] || (c.cause && v[1])],
  [3, c => v => v[0] && v[1] && (!c.weakened || v[2]), () => v => v[1] && !v[0]],
  [3, () => v => v[0] && v[1] && !v[2], () => v => v[0] && v[1] && v[2]],
  [3, c => v => v[0] && v[1] && (!c.weakened || v[2]), () => v => v[0] && v[1] && v[2]],
  [2, c => v => (v[0] || v[1]) && (!c.accepted || v[0]), () => v => v[0]],
  [3, () => v => !v[0] && v[1] && v[2], c => v => v[c.enough ? 1 : 0] && v[2]],
  [3, () => common, c => v => !sin(c)(v)],
  [5, () => formulaA, () => v => v[2]],
  [5, () => declarationA, () => v => v[2]],
  [5, () => formulaA, () => v => v[4]],
  [5, () => declarationA, () => v => v[4]],
];

// U: falls under, C: clear, O: left open, x: the side's statements clash
function verdict([n, doc, condemned], c) {
  let some = false, hit = false, miss = false;
  for (let m = 0; m < 1 << n; m++) {
    const v = Array.from({ length: n }, (_, i) => !!(m >> i & 1));
    if (!doc(c)(v)) continue;
    some = true;
    if (condemned(c)(v)) hit = true; else miss = true;
  }
  return !some ? "x" : hit && miss ? "O" : hit ? "U" : "C";
}

function answer(on) {
  const c = Object.fromEntries(CHOICES.map((choice, i) => [choice[0], !!on[i]]));
  return ROWS.map(row => verdict(row, c)).join("");
}

if (typeof module !== "undefined") module.exports = { answer, keys: CHOICES.map(c => c[0]) };
if (typeof document === "undefined") return;

const said = { U: "falls under it", C: "is clear of it", O: "leaves it open", x: "cannot be held" };
const rows = JSON.parse(document.getElementById("rows").textContent);
const on = CHOICES.map(() => false);
const box = document.getElementById("choices");

function render() {
  const result = answer(on);
  rows.forEach((row, i) => {
    document.getElementById("v" + i).textContent = said[result[i]];
  });
}
CHOICES.forEach(([, question, first, second], i) => {
  const set = document.createElement("fieldset");
  const legend = document.createElement("legend");
  legend.textContent = question;
  set.append(legend);
  const buttons = [first, second].map((text, side) => {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = text;
    b.setAttribute("aria-pressed", side === 0);
    b.addEventListener("click", () => {
      on[i] = side === 1;
      buttons.forEach((other, k) => other.setAttribute("aria-pressed", k === side));
      render();
    });
    set.append(b);
    return b;
  });
  box.append(set);
});
render();
})();
