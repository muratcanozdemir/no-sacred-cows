# Of God: what Spinoza has to assume

Ethics, Part I, Elwes translation (Project Gutenberg 3800), with Lean 4 proofs
in `Spinoza/`. Every result is about these formalisations. A different
translation of the text into Lean could change it.

## Main findings

1. **P5 needs more than its demonstration gives** (Leibniz's objection,
   `leibniz_refutes_p5`).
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
| 5 | needs an extra premise | `p5`, `shareAll_iff_p5`, `p5_of_god` |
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
| 36 | does not follow from the other premises used | `p36_fails` (without P16 or P34) |

All 36 propositions are now addressed in some form. Several only in part, and
some only by showing what would have to be added. The theorems in `Gaps.lean`
(`E1.*`) take the demonstration's steps as hypotheses, so they check its shape and
no more. The Appendix is not covered.
