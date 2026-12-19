// lake env lean site/locke/Explorer.lean > table.txt && node site/locke/test_lab.mjs table.txt
import assert from "node:assert";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const { consistent } = createRequire(import.meta.url)("../../docs/locke/explorer/lab.js");

const rows = readFileSync(process.argv[2], "utf8").trimEnd().split("\n");
assert.strictEqual(rows.length, 32);
for (const row of rows) {
  const [all, given, expected] = row.split(" ");
  assert.strictEqual(consistent(all === "1", [...given].map(c => c === "1")) ? "1" : "0", expected, row);
}
console.log("locke explorer: ok");
