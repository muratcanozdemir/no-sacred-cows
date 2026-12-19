// Three ways of being indifferent before any experience. Checked against Lean
// by site/hume/test_lab.mjs.
const fact = n => (n < 2 ? 1 : n * fact(n - 1));
const heads = run => run.filter(Boolean).length;

const PRIORS = {
  sequences: ["Every run of outcomes is as likely as any other", () => 1],
  proportions: ["Every proportion of successes is as likely as any other",
    run => fact(heads(run)) * fact(run.length - heads(run))],
  uniform: ["Nature is uniform: all succeed or all fail",
    run => (heads(run) === 0 || heads(run) === run.length ? 1 : 0)],
};

// Weights of the two ways the past can go on: success, failure.
const odds = (prior, past) => [true, false].map(next => PRIORS[prior][1]([...past, next]));

function sentence([yes, no]) {
  if (yes + no === 0) return "This prior says the past you entered cannot happen.";
  const gcd = (a, b) => (b ? gcd(b, a % b) : a);
  const g = gcd(yes, yes + no);
  return `Chance that the next one succeeds: ${yes / g} in ${(yes + no) / g}.`;
}

if (typeof module !== "undefined") module.exports = { PRIORS, odds };

if (typeof document !== "undefined") {
  const past = [];
  let prior = "sequences";
  const $ = id => document.getElementById(id);
  const draw = () => {
    $("past").textContent = past.length ? past.map(b => (b ? "nourished" : "did not")).join(", ") : "Nothing yet.";
    $("verdict").textContent = sentence(odds(prior, past));
  };
  for (const [key, [label]] of Object.entries(PRIORS)) {
    const wrap = document.createElement("label");
    const input = document.createElement("input");
    input.type = "radio";
    input.name = "prior";
    input.checked = key === prior;
    input.addEventListener("change", () => { prior = key; draw(); });
    wrap.append(input, " " + label);
    $("priors").append(wrap);
  }
  // fact() is exact up to 18 trials
  const add = b => () => { if (past.length < 17) past.push(b); draw(); };
  $("yes").addEventListener("click", add(true));
  $("no").addEventListener("click", add(false));
  $("clear").addEventListener("click", () => { past.length = 0; draw(); });
  draw();
}
