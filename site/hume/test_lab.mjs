// lake env lean site/hume/Explorer.lean > table.txt && node site/hume/test_lab.mjs table.txt
import assert from "node:assert";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const { PRIORS, odds } = createRequire(import.meta.url)("../../docs/hume/explorer/lab.js");

const rows = readFileSync(process.argv[2], "utf8").trimEnd().split("\n");
assert.strictEqual(rows.length, 127);
for (const row of rows) {
  const [bits, ...expected] = row.split(" ");
  const past = [...bits].map(c => c === "1");
  const got = Object.keys(PRIORS).map(p => odds(p, past).join(":"));
  assert.deepStrictEqual(got, expected, `past [${bits}]`);
}
console.log("hume explorer: ok");
