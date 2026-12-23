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

- Dialogues Part 2 (l.498-897, read in full): Demea/Philo on nature vs being of God;
  Cleanthes' design argument (l.577-595); Philo l.608-637 graded analogy ("wherever
  you depart in the least from the similarity you diminish proportionably the
  evidence"; circulation of blood frogs->men->sap; house vs universe);
  l.671-710 order proves design only so far as experienced to come from mind;
  equal possibility a priori of order from matter or mind; l.722-811 part to
  whole, small corner of the universe, embryo world; l.824-834 unique effect:
  "single, individual, without parallel, or specific resemblance"; l.841-895
  Copernican reply (Cleanthes) and Philo: we have other earths, Galileo's
  similarity of moon to earth; "have worlds ever been formed under your eye".
  Touches H11 (providence) a3, a4, a6 and the whole H11 design discussion.

## Done
- Hume/Treatise.lean (circle, regress, repetition, occasionalism). Commit c467565.
- literature.md fourth pass section.

- Hume/Dialogues.lean (Part II: graded analogy via feature agreement, unique
  effect / empty record, equal possibility and likelihood weights). Built.
- Hume/Providence.lean: a1_needs_no_preference, a3_needs_uniform_kind,
  a4_needs_kinds REPLACED by structured models (statement forms changed).
  SITE NOT YET UPDATED: site/hume/verdicts.json (l.467-490) and Hume/of-scepticism.md
  rows 25-28 refer to these; revisit at the site step.

## Plan (tick when done)
- [x] Placeholder audit (below). Induction.lean is already structured (priors, Laplace, sample counts); leave it.
- [ ] Replace placeholders in Induction (a1,a2,a3...), Ideas, Necessity
- [ ] Read T 1.3.2, 1.3.3 (causal maxim) -> model vs Enquiry's causal premise
- [ ] Read T 1.3.7-8 (belief as vivacity) -> Ideas/Custom
- [ ] Read T 1.3.12-13, 1.3.15 (chances, rules) -> Miracles/Providence
- [x] Dialogues Part 2
- [ ] Dialogues Parts 5, 10, 11, 12 (Part 11/12 Philo's retreat; 10 evil) -> Providence/literature
- [ ] T 1.4.2 (external world) -> Scepticism (§12)
- [ ] Verdicts/premises/repairs/site JSON for new args; writeup; README
- [ ] Gates: lake build, site checker; PR + Monitor

## Placeholder audit (statement is Bool/Unit/True-False constants; replace with models)
- Ideas (H2): a2_needs_transparency, a2_needs_no_new_degree, a4_needs_direction
- Necessity (H7): a2_needs_foresight, a3_needs_transparency, a4_needs_transparency
- Necessity (H8): a2_needs_more_than_record, a3_needs_only_this_liberty,
  a4_needs_definition, a6_needs_nearness
- Custom (H5): a1_needs_independence, a2_needs_only_two, a4_needs_finite,
  a8_needs_wisdom; (H9) a1_needs_analogy, a2_needs_uniform_kind
- Providence (H11): a1_needs_no_preference, a3_needs_uniform_kind, a4_needs_kinds
- Scepticism (H12): a3_needs_every_appearance, a4_needs_binding, a6_needs_belief,
  a7_needs_ordering, a9_needs_empty_world, a10_needs_narrow_abstract
- Miracles (H10): not yet audited line by line (a1..a4 small; a5 lottery is real)
Order of attack: Providence (needs Dialogues), then Necessity/liberty, Scepticism,
Custom, Ideas.

## State (2026-12-23, end of first Hume pass)
Done and committed: Treatise.lean, Dialogues.lean (Part II), Providence and
Necessity (H7 a3/a4) countermodels with content, site JSON (verdicts, findings),
accounts regenerated (`python3 site/build.py --accounts`), writeup paragraph,
literature.md. Build and site check green. PR opened from `hume-deeper`.
NOT done (leave for a later Hume pass, listed honestly in the PR): Dialogues
Parts 5, 10-12; Treatise 1.3.2-3, 1.3.7-13, 1.3.15, 1.4.2; placeholders in
Ideas, Custom, Scepticism, H8 liberty; Stove/Garrett/Strawson secondary.
Next philosopher: Spinoza (branch `spinoza-deeper`, state in work/spinoza.md).
