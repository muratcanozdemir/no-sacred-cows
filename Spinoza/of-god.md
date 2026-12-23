# Of God: what Spinoza has to assume

Ethics, Part I, Elwes translation (Project Gutenberg 3800), with Lean 4 proofs
in `Spinoza/`. Every result is about these formalisations. A different
translation of the text into Lean could change it.

## Main findings

1. **P5 needs more than its demonstration gives** (Leibniz's objection,
   `leibniz_refutes_p5`). By way of the modes it follows from three premises, each
   needed (`p5_by_modes`, `twins_not_pii`, `shared_not_home`,
   `bare_twins_not_immediate`).
2. **Existence is put in by hand.** The universal premises hold in an empty world
   (`void_godless`).
3. **P25 needs more than A4 read one way.** Either its converse or another
   premise. Which is disputed (see `Spinoza/literature.md`).
4. **The premises used for God do not fix which modes exist**
   (`modes_still_not_fixed`).
5. **P16 and P21 leave room for finite things only if causal chains never end**
   (`no_finite_things`, `regress_follows_unending`).

## Corrections made along the way

- Axiom 5 was missing at first. The earlier world `creation` breaks it, so the
  results that relied on it were redone in `cosmos`. The mode in `model` breaks
  it too; `model` only shows that two premises about substances are compatible.
- "God is divisible if modes are parts" is answered in the note to P15: such
  parts are distinguished "not really, but modally". The counterexample shows
  that the formal definition of division needs that distinction, not that
  Spinoza overlooked it.

## All 36 propositions

| P | Status | Note or theorem |
|---|---|---|
| 1 | proved, weak form | `p1`: a substance is not a mode; "prior" is not modelled |
| 2 | true by definition on one reading, false on the other | `p2_weak_reading_fails` |
| 3 | proved from A4, A5 | `p3_general` |
| 4 | follows if modes differ only where attributes do, which is what "setting aside" them asserts | `E1.p4` |
| 5 | fails as written; the premises that give it are equivalent to it or deny God many attributes | `leibniz_refutes_p5`, `p5`, `shareAll_iff_p5`, `p5_of_god` |
| 6 | proved from A4, D3 | `p3`, `no_external_cause` |
| 7 | proved if everything has a cause | `p7` |
| 8 | follows from P5; the countermodel to Note I omits its premise about negation | `p8`, `p8_not_from_p7` |
| 9 | D4 gives no link between reality and attributes; the note to P10 states one | `E1.p9`, `p9_needs_measure` (nearly immediate) |
| 10 | follows if an attribute is its substance, which then allows one attribute each | `p10_by_identity`, `identified_attributes_collapse` |
| 11 | the second proof needs that nothing prevents God; the same steps would prove rivals | `E1.p11`, `E1.p11_needs_consistency`, `void_godless` |
| 12 | partly proved | `indivisible_short`, `no_substantial_parts` |
| 13 | partly proved | as P12 |
| 14 | proved from P11, P5 | `p14` |
| 15 | proved with `Exhaustive` | `p15` |
| 16 | "infinitely many" needs two added premises; "all" does not follow from them | `p16_infinitely`, `infinitely_not_all` |
| 17 | proved in part | `p17`, `only_god_free` |
| 18 | follows from P15 and P16 corollary I | `p15`, `god_causes_all` |
| 19 | with eternity read as necessary existence, it is P11 applied to God and each attribute | `E1.p19` |
| 20 | reading essence and existence as what holds in each world proves too much | `essence_is_any_necessary_existence` |
| 21 | holds if what follows absolutely leaves nothing of its kind outside it | `E1.p21` |
| 22 | follows from P21 if infinity is inherited | `E1.p22` |
| 23 | holds if chains of infinite modes end | `p23`, `p23_needs_wellfounded` |
| 24 | needs a premise beyond D1, and an essence that is not just necessary existence | `p24`, `p24_modal_clash` |
| 25 | needs the converse of A4 (existence only; essence not modelled) | `p25_needs_converse` |
| 26 | an instance of P16 corollary I, taking a determination to be a thing God causes | `E1.p26` |
| 27 | holds for a necessary cause | `p27` |
| 28 | fits with P21 only given unending chains | `regress_p28`, `regress_follows_unending` |
| 29 | holds given a necessary nature that determines the modes | `E1.p29`, `series_contingent` |
| 30 | "nothing else" follows; "must comprehend" does not from A6 | `p30_nothing_else`, `p30_not_all` |
| 31 | needs the premise that intellect is not God himself | `p31` |
| 32 | proved for modes God causes | `only_god_free` |
| 33 | given a necessary nature, equivalent to its premise | `determines_iff_necessitarian` |
| 34 | same difficulty as P20 | `necessary_coincide` |
| 35 | with "in God's power" read as possible, equivalent to P33 | `p35_iff_necessitarian` |
| 36 | does not follow from the other premises used; does if no power is idle | `p36_fails` (without P16 or P34), `E1.p36_by_power` |

All 36 propositions are now addressed in some form. Several only in part, and
some only by showing what would have to be added. The theorems in `Gaps.lean`
(`E1.*`) take the demonstration's steps as hypotheses, so they check its shape and
no more. The Appendix is not covered.

<!-- Generated by `python3 site/build.py --accounts`; edit site/*.json instead. -->

## Premises, repairs and sources

What was read for each source is in `literature.md`.

| P | Verdict | Premise added, or repair | Source |
|---|---|---|---|
| 5 | fails as written | Resolved at a cost. Two routes. (1) Descartes' one principal attribute to each substance (Principia I.53) gives P5 but denies God many attributes; Spinoza's own Short Treatise (I.2) argues that there are not two like substances because each is perfect in its kind and two alike would limit each other, which with I, D2 is P5 in other words and rests on God's goodness, which the Ethics does not use. (2) Through the modes, in the spirit of the reply Nakamura reports from Garrett: each mode is in exactly one substance, modes of one nature are one mode, and each substance has in each attribute the mode that follows from it absolutely (I, P21). Then substances sharing an attribute share that mode, so are one. All three are needed (a countermodel for each), P21 is stated of God's attributes only, and the second is the Leibnizian principle applied to modes. | Descartes, Principia I.53; Spinoza, Short Treatise I.2; Nakamura (arXiv:2605.02331) section 2.3, on Garrett (1990, 2018), second hand |
| 7 | needs a premise | For each thing there is something that causes it or prevents it. | Spinoza, Principles of Descartes' Philosophy I, axiom 11: "Nothing exists of which we may not ask, what is the cause (or reason) of its existence", the cause being external or in the thing's own nature. It repeats Descartes, Second Replies, axiom 1. |
| 10 | needs a premise | A mode involves the concept of no attribute but its own; an attribute is not shared out among substances. | Related but not the same: Descartes, Principia I.53, "cuiusque substantiae unum esse praecipuum attributum" (each substance has one principal attribute). That allows only one each. |
| 11 | needs a premise | For each thing there is something that causes it or prevents it. | Spinoza, Principles of Descartes' Philosophy I, axiom 11: "Nothing exists of which we may not ask, what is the cause (or reason) of its existence", the cause being external or in the thing's own nature. It repeats Descartes, Second Replies, axiom 1. |
| 12 | needs a premise | A whole is conceived through its parts. | Aristotle, Metaphysics VII.10, raises the question and divides the answer: parts of the formula are prior to the whole, material parts often are not. So the premise holds only for some senses of part. |
| 13 | needs a premise | A whole is conceived through its parts. | Aristotle, Metaphysics VII.10, raises the question and divides the answer: parts of the formula are prior to the whole, material parts often are not. So the premise holds only for some senses of part. |
| 15 | needs a premise | Whatever is not a substance is a mode of one. | Spinoza's own I, A1 with D3 and D5. |
| 16 | needs a premise | Something follows under each attribute, and no mode falls under two. | none found in what was read |
| 20 | needs a premise | Two necessary things can have different essences. | none found in what was read |
| 21 | needs a premise | What follows absolutely from the infinite is limited by nothing of its kind, and passes infinity on. | Related: Descartes' axiom 4, that whatever perfection a thing has is in its cause. It runs from effect to cause, not from cause to effect. |
| 22 | needs a premise | What follows absolutely from the infinite is limited by nothing of its kind, and passes infinity on. | Related: Descartes' axiom 4, that whatever perfection a thing has is in its cause. It runs from effect to cause, not from cause to effect. |
| 23 | needs a premise | Chains among infinite modes end; chains among finite things do not. | Aristotle, Metaphysics II.2: there is a first principle, and causes are not an infinite series. This gives the ending of chains, and denies it to finite causes, where Spinoza needs chains that do not end. |
| 24 | needs a premise | Two necessary things can have different essences. | none found in what was read |
| 25 | needs a premise | To conceive one thing through another is for the second to cause the first. | Spinoza, On the Improvement of the Understanding, section 92: "the knowledge of an effect is nothing else than the acquisition of more perfect knowledge of its cause." |
| 27 | needs a premise | God's nature is the same however things are, and it fixes which modes exist. | none found in what was read |
| 28 | needs a premise | Chains among infinite modes end; chains among finite things do not. | Aristotle, Metaphysics II.2: there is a first principle, and causes are not an infinite series. This gives the ending of chains, and denies it to finite causes, where Spinoza needs chains that do not end. |
| 29 | needs a premise | God's nature is the same however things are, and it fixes which modes exist. | none found in what was read |
| 30 | fails as written | Resolved by a charitable reading. Read "must comprehend the attributes and modifications, and nothing else" as limiting what intellect comprehends, not as saying it comprehends all of them. | none needed |
| 31 | needs a premise | Intellect is something distinct from God absolutely considered. | Spinoza, Short Treatise I.9, places intellect in natura naturata, among the modes that depend on God. The contrary tradition: Aristotle, Metaphysics XII.9 (divine thought thinks itself), and Aquinas, Summa I q.14 a.4 (in God intellect and what is understood are one). |
| 33 | needs a premise | A divine nature instantiated in one world is instantiated in every world: P11 read across worlds, so that the God of another possible order would also exist here. | I, P7 (existence belongs to the nature of substance); the demonstration of P33 uses it in the words "illa etiam deberet existere". Read within one world only, P11 leaves each world its own one God. |
| 34 | needs a premise | Two necessary things can have different essences. | none found in what was read |
| 36 | fails as written | Resolved at a cost. Keep the demonstration's citations, that each thing expresses God's power, and add that no power is idle. | none found for the added premise |
