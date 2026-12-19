// The models of site/locke/Explorer.lean, searched again for the page.
const STAGES = [0, 1, 2];
const has = (r, x, y) => (r >> (3 * x + y)) & 1;
const every = f => STAGES.every(x => STAGES.every(y => f(x, y)));
const recalls = (all, x, y) => (x === 1 && y === 0) || (x === 2 && y === 1) || (all && x === 2 && y === 0);
const direct = (all, x, y) => x === y || recalls(all, x, y) || recalls(all, y, x);
const countable = p =>
  STAGES.every(x => has(p, x, x)) &&
  every((x, y) => !has(p, x, y) || has(p, y, x)) &&
  every((x, y) => STAGES.every(z => !has(p, x, y) || !has(p, y, z) || has(p, x, z)));
const sufficient = (all, p) => every((x, y) => !recalls(all, x, y) || has(p, x, y));
const onlyConscious = (all, a) => every((x, y) => !has(a, x, y) || direct(all, x, y));

// Is there an identity p and a desert relation a satisfying the chosen claims?
function consistent(all, on) {
  for (let p = 0; p < 512; p++) {
    if ((on[0] && !countable(p)) || (on[1] && !sufficient(all, p))) continue;
    for (let a = 0; a < 512; a++)
      if ((!on[2] || a === p) && (!on[3] || onlyConscious(all, a))) return true;
  }
  return false;
}

if (typeof module !== "undefined") module.exports = { consistent };

if (typeof document !== "undefined") {
  const on = [true, true, true, true];
  let all = false;
  const names = [
    "Persons are things one can count",
    "Consciousness of a deed makes one its doer",
    "One answers for all and only what one's person did",
    "One answers only for what consciousness reaches",
  ];
  const box = document.getElementById("choices");
  const out = document.getElementById("result");
  function render() {
    const item = document.createElement("li");
    item.textContent = consistent(all, on)
      ? "These can all be true of the general."
      : "These cannot all be true of the general.";
    out.replaceChildren(item);
  }
  function toggle(name, pressed, change) {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = name;
    b.setAttribute("aria-pressed", pressed);
    b.addEventListener("click", () => {
      b.setAttribute("aria-pressed", change());
      render();
    });
    box.append(b);
  }
  names.forEach((name, i) => toggle(name, true, () => (on[i] = !on[i])));
  toggle("The general also recalls the flogging", false, () => (all = !all));
  render();
}
