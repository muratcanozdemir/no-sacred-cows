// A world is a list of substances; each is a bit mask over attributes A, B, C.
// The premises mirror the definitions in Spinoza/*.lean.
const ALL = 7;
const PREMISES = {
  D: ["Same attributes, same substance", w => w.every((s, i) => w.every((t, j) => i === j || s !== t))],
  O: ["At most one attribute each", w => w.every(s => (s & (s - 1)) === 0)],
  S: ["Share one attribute, share all", w => w.every(s => w.every(t => !(s & t) || s === t))],
  G: ["God exists, with every attribute", w => w.includes(ALL)],
  N: ["No attributes are a proper part of another’s", w => w.every(s => w.every(t => (s & t) !== s || s === t))],
  E: ["Every substance has an attribute", w => w.every(s => s !== 0)],
};
const p5 = w => w.every((s, i) => w.every((t, j) => i === j || !(s & t)));

// Every world of up to four substances.
function* worlds(size = 0, from = 0, acc = []) {
  yield acc;
  if (acc.length < 4) for (let m = from; m <= ALL; m++) yield* worlds(size + 1, m, [...acc, m]);
}
function search(keys) {
  let satisfiable = false;
  for (const w of worlds()) {
    if (!keys.every(k => PREMISES[k][1](w))) continue;
    satisfiable = true;
    if (!p5(w)) return { counter: w, satisfiable };
  }
  return { counter: null, satisfiable };
}
// Theorems that cover a premise set, checked in order.
function theorem(keys) {
  const has = (...k) => k.every(x => keys.includes(x));
  if (has("D", "O")) return "p5";
  if (has("D", "S")) return "shareAll_iff_p5";
  if (has("D", "G", "N")) return "p5_of_god";
  return null;
}

if (typeof document !== "undefined") {
  const PRESETS = [["Leibniz", [3, 6], "D"], ["Twins", [1, 1], "O"], ["God and a rival", [7, 2], "DGE"], ["God alone", [7], "DGN"]];
  const $ = id => document.getElementById(id);
  let world = [3, 6], on = new Set(["D"]);

  const button = (text, pressed, click, label) => {
    const b = document.createElement("button");
    b.type = "button"; b.textContent = text; b.onclick = click;
    if (pressed !== null) b.setAttribute("aria-pressed", pressed);
    if (label) b.setAttribute("aria-label", label);
    return b;
  };

  function verdict() {
    const broken = [...on].filter(k => !PREMISES[k][1](world));
    if (broken.length) return "This world breaks a chosen premise: " + broken.map(k => PREMISES[k][0].toLowerCase()).join("; ") + ".";
    return p5(world)
      ? "Proposition 5 holds in this world. One world proves nothing general."
      : "Countermodel: every chosen premise holds and Proposition 5 fails.";
  }

  function draw(message) {
    const body = document.querySelector("#world tbody");
    body.replaceChildren(...world.map((s, i) => {
      const tr = document.createElement("tr");
      const cell = node => { const td = document.createElement("td"); td.append(node); tr.append(td); };
      cell(String(i + 1) + (s === ALL ? " (God)" : ""));
      [1, 2, 4].forEach((bit, a) => {
        const name = `Substance ${i + 1}, attribute ${"ABC"[a]}`;
        const b = button(s & bit ? "✓" : "–", Boolean(s & bit), () => { world[i] ^= bit; draw(); document.querySelector(`[aria-label="${name}"]`).focus(); }, name);
        b.className = "cell"; cell(b);
      });
      cell(button("Remove", null, () => { world.splice(i, 1); draw(); $("add").focus(); }, `Remove substance ${i + 1}`));
      return tr;
    }));
    $("premises").replaceChildren(...Object.entries(PREMISES).map(([k, [text, test]]) => {
      const label = document.createElement("label"), box = document.createElement("input");
      box.type = "checkbox"; box.id = "premise-" + k; box.checked = on.has(k);
      box.onchange = () => { box.checked ? on.add(k) : on.delete(k); draw(); $(box.id).focus(); };
      label.append(box, `${text} (${test(world) ? "true here" : "false here"})`);
      return label;
    }));
    $("add").disabled = world.length >= 4;
    $("verdict").textContent = message || verdict();
  }

  $("presets").append(...PRESETS.map(([name, w, keys]) => button(name, null, () => { world = [...w]; on = new Set(keys); draw(); })));
  $("add").onclick = () => { world.push(0); draw(); };
  $("search").onclick = () => {
    const keys = [...on], r = search(keys);
    if (r.counter) { world = [...r.counter]; return draw("Found one. Every chosen premise holds and Proposition 5 fails."); }
    if (!r.satisfiable) return draw("No small world satisfies all of these premises at once, so this says nothing for P5.");
    const t = theorem(keys);
    draw("No counterexample with up to four substances and three attributes. " + (t ? `The Lean theorem ${t} proves it in general.` : "That is a search, not a proof."));
  };
  draw();

  const follow = mode => {
    const ends = mode === "end";
    document.querySelectorAll("[data-follow]").forEach(b => b.setAttribute("aria-pressed", b.dataset.follow === mode));
    document.querySelectorAll("#chain li").forEach((li, i) => li.classList.toggle("no", ends && i > 0));
    $("followv").textContent = ends
      ? "No finite thing follows from God: whatever a finished derivation reaches is infinite (no_finite_things)."
      : "Every finite thing follows, each from God and the next one, without end (regress_follows_unending).";
  };
  document.querySelectorAll("[data-follow]").forEach(b => b.onclick = () => follow(b.dataset.follow));
  follow("end");
} else {
  module.exports = { PREMISES, p5, search, theorem };
}
