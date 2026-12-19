// lake env lean site/kant/Explorer.lean > table.txt && node site/kant/test_lab.mjs table.txt
import assert from "node:assert";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const { verdicts } = createRequire(import.meta.url)("../../docs/kant/explorer/lab.js");

const rows = readFileSync(process.argv[2], "utf8").trimEnd().split("\n");
assert.strictEqual(rows.length, 6);
for (const row of rows) {
  const [maxim, width, ...expected] = row.split(" ");
  assert.deepStrictEqual(verdicts(maxim, width).map(v => v ? "1" : "0"), expected, row);
}
console.log("kant explorer: ok");
