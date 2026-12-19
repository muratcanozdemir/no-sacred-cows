// Choosing a node marks everything that cites it, directly or through others.
function dependents(graph, id) {
  const by = {};
  for (const [node, { cites }] of Object.entries(graph)) for (const c of cites) (by[c] ||= []).push(node);
  const seen = new Set(), queue = [id];
  while (queue.length) for (const next of by[queue.pop()] || []) if (!seen.has(next) && next !== id) { seen.add(next); queue.push(next); }
  return { direct: by[id] || [], all: seen };
}

if (typeof document !== "undefined") {
  const graph = JSON.parse(document.getElementById("graph").textContent);
  const nodes = [...document.querySelectorAll(".node")];
  const panel = document.getElementById("panel");
  const choose = id => {
    if (!graph[id]) return;
    const { direct, all } = dependents(graph, id), { label, cites, href } = graph[id];
    nodes.forEach(n => {
      n.classList.toggle("chosen", n.dataset.id === id);
      n.classList.toggle("rests", all.has(n.dataset.id));
      n.classList.toggle("cited", cites.includes(n.dataset.id));
      n.setAttribute("aria-pressed", n.dataset.id === id);
    });
    document.querySelector(".map").classList.add("dim");
    const title = document.createElement("strong");
    title.textContent = label;
    const text = document.createTextNode(`: ${all.size} ${panel.dataset.noun || "propositions"} rest on it (filled), ${direct.length} directly. It cites ${cites.length} (outlined). `);
    panel.replaceChildren(title, text);
    if (href) { const a = document.createElement("a"); a.href = href; a.textContent = "Open " + label; panel.append(a); }
  };
  nodes.forEach(n => n.onclick = () => choose(n.dataset.id));
  addEventListener("hashchange", () => choose(location.hash.slice(1)));
  choose(location.hash.slice(1));
} else {
  module.exports = { dependents };
}
