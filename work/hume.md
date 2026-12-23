# Hume deeper run: state

Branch `hume-deeper`. Started 2026-12-23.

## Sources (refetch into /tmp/dl/)
- Treatise: https://www.gutenberg.org/cache/epub/4705/pg4705.txt
  (1.3 lines 2732-6614; 1.3.2 2872, 1.3.3 3062, 1.3.6 3357, 1.3.7 3605,
  1.3.14 5765, 1.3.15 6395; 1.4.1 6619, 1.4.2 6855)
- Dialogues: https://www.gutenberg.org/cache/epub/4583/pg4583.txt
  (Parts: 2 l.498, 5 l.1307, 10 l.2219, 11 l.2594, 12 l.2987)
- Enquiry: Gutenberg 9662 (already read in full in earlier passes)

## Reading log
- T 1.3.6 (read in full): circle, power regress, inference by association.
- T 1.3.14 (read in full): repetition adds nothing; necessity in mind;
  occasionalism vs copy principle; two definitions; four corollaries.
  Corollary 2: no moral/physical necessity distinction; no power/exercise.

## Done
- Hume/Treatise.lean (circle, regress, repetition, occasionalism). Commit c467565.
- literature.md fourth pass section.

## Plan (tick when done)
- [ ] Placeholder audit: list Bool-constant countermodels in Hume/*.lean
- [ ] Replace placeholders in Induction (a1,a2,a3...), Ideas, Necessity
- [ ] Read T 1.3.2, 1.3.3 (causal maxim) -> model vs Enquiry's causal premise
- [ ] Read T 1.3.7-8 (belief as vivacity) -> Ideas/Custom
- [ ] Read T 1.3.12-13, 1.3.15 (chances, rules) -> Miracles/Providence
- [ ] Read Dialogues Parts 2, 5, 10-12 -> Providence (§11), design arguments
- [ ] T 1.4.2 (external world) -> Scepticism (§12)
- [ ] Verdicts/premises/repairs/site JSON for new args; writeup; README
- [ ] Gates: lake build, site checker; PR + Monitor
