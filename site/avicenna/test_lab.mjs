// lake env lean site/avicenna/Explorer.lean > table.txt && node site/avicenna/test_lab.mjs table.txt
import assert from "node:assert";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const { answer, size } = createRequire(import.meta.url)("../../docs/avicenna/explorer/lab.js");

const rows = readFileSync(process.argv[2], "utf8").trimEnd().split("\n");
assert.strictEqual(rows.length, 2 ** size);
for (const row of rows) {
  const [on, expected] = row.split(" ");
  assert.strictEqual(answer([...on].map(c => c === "1")), expected, row);
}
console.log("avicenna explorer: ok");
