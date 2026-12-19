// lake env lean site/Explorer.lean > table.txt && node site/test_explorer.mjs table.txt
import assert from "node:assert";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const require = createRequire(import.meta.url);
const { PREMISES, p5, search, theorem } = require("../docs/spinoza/explorer/lab.js");
const { dependents } = require("../docs/map.js");
const keys = ["D", "O", "S", "G", "N", "E"];
assert.deepStrictEqual(Object.keys(PREMISES), keys);

const rows = readFileSync(process.argv[2], "utf8").trimEnd().split("\n").map(line => {
  const [world, bits] = line.split(" ");
  return { world: world ? world.split(",").map(Number) : [], bits };
});
assert.strictEqual(rows.length, 495);
assert.strictEqual(new Set(rows.map(r => r.world.join())).size, 495);
for (const { world, bits } of rows) {
  const js = [...keys.map(k => PREMISES[k][1](world)), p5(world)].map(Number).join("");
  assert.strictEqual(js, bits, `world [${world}]`);
}

// The search agrees with Lean for every set of premises, and never names a
// theorem for a set that has a counterexample.
for (let mask = 0; mask < 64; mask++) {
  const chosen = keys.filter((_, i) => mask & (1 << i));
  const fits = rows.filter(r => chosen.every(k => r.bits[keys.indexOf(k)] === "1"));
  const result = search(chosen);
  assert.strictEqual(Boolean(result.counter), fits.some(r => r.bits[6] === "0"), chosen.join());
  if (theorem(chosen)) assert.strictEqual(result.counter, null, chosen.join());
}

const graph = { a: { cites: [] }, b: { cites: ["a"] }, c: { cites: ["b"] } };
assert.deepStrictEqual([...dependents(graph, "a").all].sort(), ["b", "c"]);
console.log("explorer and map: ok");
