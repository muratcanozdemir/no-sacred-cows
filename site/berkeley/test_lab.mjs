// lake env lean site/berkeley/Explorer.lean > table.txt && node site/berkeley/test_lab.mjs table.txt
import assert from "node:assert";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const { unconceived } = createRequire(import.meta.url)("../../docs/berkeley/explorer/lab.js");

const rows = readFileSync(process.argv[2], "utf8").trimEnd().split("\n");
assert.strictEqual(rows.length, 8);
for (const row of rows) {
  const [given, expected] = row.split(" ");
  assert.strictEqual(unconceived([...given].map(c => c === "1")) ? "1" : "0", expected, row);
}
console.log("berkeley explorer: ok");
