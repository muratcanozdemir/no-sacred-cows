// The verdicts of site/kant/Explorer.lean, computed again for the page.
// Three agents; the first is the one who asks.
const AGENTS = [0, 1, 2];
const LAWS = { all: () => true, me: a => a === 0 };
const MAXIMS = {
  promise: {
    name: "Borrow on a false promise",
    possible: law => AGENTS.some(a => !law(a)),
    works: law => AGENTS.some(a => !law(a)),
  },
  death: {
    name: "End my life to be rid of misery",
    possible: () => true,
    works: () => true,
  },
  alone: {
    name: "Do what pays only if nobody else does it (kill a rival; take an empty court)",
    possible: () => true,
    works: law => AGENTS.every(a => !law(a) || a === 0),
  },
};

// [inconceivable, self-defeating]
function verdicts(maxim, width) {
  const m = MAXIMS[maxim], law = LAWS[width];
  return [!m.possible(law), !m.works(law)];
}

if (typeof module !== "undefined") module.exports = { MAXIMS, verdicts };

if (typeof document !== "undefined") {
  let maxim = "promise", width = "all";
  const box = document.getElementById("maxims");
  const out = document.getElementById("verdicts");
  const button = (parent, text, pressed, act) => {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = text;
    b.setAttribute("aria-pressed", pressed());
    b.addEventListener("click", () => { act(); render(); });
    parent.append(b);
  };
  function render() {
    box.replaceChildren();
    for (const [key, m] of Object.entries(MAXIMS))
      button(box, m.name, () => maxim === key, () => { maxim = key; });
    const widths = document.getElementById("widths");
    widths.replaceChildren();
    button(widths, "A law for everyone", () => width === "all", () => { width = "all"; });
    button(widths, "A law that fits only me", () => width === "me", () => { width = "me"; });
    const [logical, practical] = verdicts(maxim, width);
    out.textContent =
      `Could it still be done? ${logical ? "No: condemned." : "Yes: passes."} ` +
      `Would it still work? ${practical ? "No: condemned." : "Yes: passes."}`;
  }
  render();
}
