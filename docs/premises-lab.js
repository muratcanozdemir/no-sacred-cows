// The page side of an explorer: premises to switch on, and what then follows in
// every model of the sizes searched.
function premisesLab(premises, conclusions, answer) {
  const on = premises.map(() => false);
  const box = document.getElementById("choices");
  const out = document.getElementById("result");
  const said = { 1: "Follows.", 0: "Does not follow.", x: "These premises cannot all be true in any model searched." };
  function render() {
    const result = answer(on);
    out.replaceChildren(...conclusions.map((name, i) => {
      const item = document.createElement("li");
      item.textContent = `${name} ${said[result[i]]}`;
      return item;
    }));
  }
  premises.forEach((name, i) => {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = name;
    b.setAttribute("aria-pressed", false);
    b.addEventListener("click", () => {
      on[i] = !on[i];
      b.setAttribute("aria-pressed", on[i]);
      render();
    });
    box.append(b);
  });
  render();
}
