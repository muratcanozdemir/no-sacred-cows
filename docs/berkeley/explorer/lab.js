// The models of site/berkeley/Explorer.lean, searched again for the page.
const WORLDS = [0, 1], PROPS = [0, 1, 2, 3];
const bit = (n, i) => (n >> i) & 1;
const holds = (d, w, p) => bit(d, 4 * w + p);
const PREMISES = [
  (c, d) => WORLDS.every(w => PROPS.every(p => !holds(d, w, p) || bit(p, w))),
  (c, d) => WORLDS.every(w => PROPS.every(p => !holds(d, w, p) || bit(c, w))),
  (c, d) => WORLDS.every(w => PROPS.every(p => !bit(p, w) || WORLDS.some(v => holds(d, v, p)))),
];

// Is there a model of the chosen premises with the thing somewhere unconceived?
function unconceived(on) {
  for (let c = 0; c < 3; c++)
    for (let d = 0; d < 256; d++)
      if (on.every((chosen, i) => !chosen || PREMISES[i](c, d))) return true;
  return false;
}

if (typeof module !== "undefined") module.exports = { unconceived };

if (typeof document !== "undefined") {
  const on = [true, true, true];
  const names = ["Conceiving is truthful", "To conceive something of a thing is to conceive it", "How a thing is could be so conceived"];
  const box = document.getElementById("choices");
  const out = document.getElementById("result");
  function render() {
    const item = document.createElement("li");
    item.textContent = unconceived(on)
      ? "A thing can exist unconceived."
      : "Every thing is conceived, in every situation.";
    out.replaceChildren(item);
  }
  names.forEach((name, i) => {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = name;
    b.setAttribute("aria-pressed", "true");
    b.addEventListener("click", () => {
      on[i] = !on[i];
      b.setAttribute("aria-pressed", on[i]);
      render();
    });
    box.append(b);
  });
  render();
}
