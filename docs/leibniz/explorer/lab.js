// The twins of site/leibniz/Explorer.lean, computed again for the page.
const SIZE = 6;
const MOVES = [];
for (let k = 0; k < SIZE; k++) MOVES.push(i => (i + k) % SIZE);
for (let k = 0; k < SIZE; k++) MOVES.push(i => (k + SIZE - i) % SIZE);

function twins(marks) {
  const kept = MOVES.filter(s => marks.every((m, i) => m === marks[s(i)]));
  return marks.map((_, i) => kept.some(s => s(i) !== i));
}

if (typeof module !== "undefined") module.exports = { SIZE, twins };

if (typeof document !== "undefined") {
  const marks = Array(SIZE).fill(false);
  const box = document.getElementById("choices");
  const out = document.getElementById("twins");
  function render() {
    const found = twins(marks);
    const names = found.flatMap((t, i) => (t ? [i + 1] : []));
    out.replaceChildren(...[
      names.length ? `Monads with a twin: ${names.join(", ")}.` : "No two monads are alike.",
      marks.some(m => m !== marks[0]) ? "The qualities differ, so a change could be seen (§8)." : "All the qualities are the same (§8 fails).",
    ].map(text => {
      const item = document.createElement("li");
      item.textContent = text;
      return item;
    }));
  }
  marks.forEach((_, i) => {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = `Monad ${i + 1}`;
    b.setAttribute("aria-pressed", "false");
    b.addEventListener("click", () => {
      marks[i] = !marks[i];
      b.setAttribute("aria-pressed", marks[i]);
      render();
    });
    box.append(b);
  });
  render();
}
