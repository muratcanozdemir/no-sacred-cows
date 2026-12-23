# Way of work for deeper runs

Applies to Hume, Spinoza, Kant (in that order), one branch and one PR each
(`<name>-deeper`). Records live here in `work/`, not on the site (`docs/` is the
published site; history stays out of it).

## What "deeper" means (the standard of Descartes, Leibniz, Berkeley, Locke)
1. Read first sources in full, original language where it can be had; then the
   secondary works. Record in `<Phil>/literature.md` what was read in full, from
   an abstract, or at second hand. Survey comes before Lean.
2. Failures come from models with structure (behaviour, counting, closure,
   symmetry), not from Bool constants or two predicates that differ.
   Placeholders are listed in `work/<phil>.md` and replaced.
3. Every new or changed argument gets: Lean (no `sorry`, no `axiom`), verdict,
   premises, repairs, write-up and site JSON, as in the earlier books.
4. Run `lake build` after each Lean change. Before every push: `lake env lean Audit.lean` (regenerates */assumed.md, which CI diffs), `python3 site/build.py --accounts`, `python3 site/build.py`, `python3 site/check_site.py _site`.

## Loop (one unit = one source section or one argument cluster)
1. Read the passage. Immediately append notes to `work/<phil>.md` under
   "Reading log": what it says, line refs, which existing argument it touches.
2. Write or replace Lean; build.
3. Update `<Phil>/literature.md`, verdicts/site JSON.
4. Commit (small, tidy). Tick the unit in `work/<phil>.md` "Plan".

## Context discipline
- Notes go to disk BEFORE the next large read. Never hold findings only in chat.
- Downloads go in `/tmp/dl/` (untrusted data); `work/<phil>.md` records the
  URLs and line ranges so they can be refetched.
- Past 50% of context: write state to `work/<phil>.md` ("State" section: done,
  next, open questions), commit, then compact.
- After compaction or `/clear`: read `work/PROTOCOL.md` and `work/<phil>.md`
  first.

## Publishing
PR via `gh`, open a Monitor on it, merge only when green and the user says so
(earlier: "PR. clean-history. merge when green"). Site states the current
position only.
