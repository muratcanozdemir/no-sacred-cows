// lake env lean site/descartes/Explorer.lean > table.txt && node site/descartes/test_lab.mjs table.txt
import assert from "node:assert";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const { CHOICES, SHOWN, closure } = createRequire(import.meta.url)("../../docs/descartes/explorer/lab.js");

const rows = readFileSync(process.argv[2], "utf8").trimEnd().split("\n");
assert.strictEqual(rows.length, 16);
for (const row of rows) {
  const [given, expected] = row.split(" ");
  const base = Object.keys(CHOICES).filter((_, i) => given[i] === "1");
  const got = closure(base);
  assert.strictEqual(Object.keys(SHOWN).map(k => got.has(k) ? "1" : "0").join(""), expected, row);
}
console.log("descartes explorer: ok");
