// The closure of Descartes/Circle.lean, computed again for the page.
const CHOICES = {
  premises: "The premises of the proofs of God, while I attend to them",
  god: "That God exists, seen without argument",
  rule: "The rule of truth, by the natural light",
  memory: "My memory of what I have proved",
};
const SHOWN = {
  premises: "The premises",
  god: "God exists and does not deceive",
  rule: "Whatever I clearly perceive is true",
  remembered: "What I remember having proved",
};
const RULES = [
  [["rule"], "premises"],
  [["premises"], "god"],
  [["god"], "rule"],
  [["rule", "memory"], "remembered"],
];

function closure(base) {
  const got = new Set(base);
  for (let round = 0; round < RULES.length; round++)
    for (const [needs, gives] of RULES)
      if (needs.every(n => got.has(n))) got.add(gives);
  return got;
}

if (typeof module !== "undefined") module.exports = { CHOICES, SHOWN, closure };

if (typeof document !== "undefined") {
  const chosen = new Set();
  const box = document.getElementById("choices");
  const out = document.getElementById("certain");
  function render() {
    const got = closure(chosen);
    out.replaceChildren(...Object.entries(SHOWN).map(([key, text]) => {
      const item = document.createElement("li");
      item.textContent = `${text}: ${got.has(key) ? "certain" : "not certain"}.`;
      return item;
    }));
  }
  for (const [key, text] of Object.entries(CHOICES)) {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = text;
    b.setAttribute("aria-pressed", "false");
    b.addEventListener("click", () => {
      chosen.delete(key) || chosen.add(key);
      b.setAttribute("aria-pressed", chosen.has(key));
      render();
    });
    box.append(b);
  }
  render();
}
