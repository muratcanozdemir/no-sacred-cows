// lake env lean site/theology/justification/Explorer.lean > table.txt && node site/theology/justification/test_lab.mjs table.txt
import assert from "node:assert";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const require = createRequire(import.meta.url);
const { answer, keys } = require("../../../docs/theology/justification/explorer/lab.js");
const claims = require("./claims.json");

const rows = readFileSync(process.argv[2], "utf8").trimEnd().split("\n");
assert.strictEqual(rows.length, 2 ** keys.length);
for (const row of rows) {
  const [on, expected] = row.split(" ");
  assert.strictEqual(answer([...on].map(c => c === "1")), expected, row);
}

// what the page states, the explorer must show under the same reading
const letter = { under: "U", clear: "C", open: "O" };
for (const claim of claims) {
  for (const key of Object.keys(claim.set)) assert(keys.includes(key), key);
  const shown = answer(keys.map(k => !!claim.set[k]));
  assert.strictEqual(shown[claim.row], letter[claim.verdict], `${claim.thm}: ${shown}`);
}
console.log("justification explorer: ok");
