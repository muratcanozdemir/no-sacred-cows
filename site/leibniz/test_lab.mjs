// lake env lean site/leibniz/Explorer.lean > table.txt && node site/leibniz/test_lab.mjs table.txt
import assert from "node:assert";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const { SIZE, twins } = createRequire(import.meta.url)("../../docs/leibniz/explorer/lab.js");

const rows = readFileSync(process.argv[2], "utf8").trimEnd().split("\n");
assert.strictEqual(rows.length, 2 ** SIZE);
for (const row of rows) {
  const [given, expected] = row.split(" ");
  const got = twins([...given].map(c => c === "1"));
  assert.strictEqual(got.map(t => (t ? "1" : "0")).join(""), expected, row);
}
console.log("leibniz explorer: ok");
