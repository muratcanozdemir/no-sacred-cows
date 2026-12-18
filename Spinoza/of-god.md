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

"Not formalised" means no claim either way.

| P | Status | Note or theorem |
|---|---|---|
| 1 | proved, weak form | `p1`: a substance is not a mode; "prior" is not modelled |
| 2 | true by definition on one reading, false on the other | `p2_weak_reading_fails` |
| 3 | proved from A4, A5 | `p3_general` |
| 4 | taken as a premise | `AttrDiscernible` |
| 5 | needs an extra premise | `p5`, `shareAll_iff_p5`, `p5_of_god` |
| 6 | proved from A4, D3 | `p3`, `no_external_cause` |
| 7 | proved if everything has a cause | `p7` |
| 8 | follows from P5; the countermodel to Note I omits its premise about negation | `p8`, `p8_not_from_p7` |
| 9 | not formalised | needs a measure of "reality" |
| 10 | not formalised | needs attributes to be conceivable things |
| 11 | taken as a premise | `GodExists`, `void_godless` |
| 12 | partly proved | `indivisible_short`, `no_substantial_parts` |
| 13 | partly proved | as P12 |
| 14 | proved from P11, P5 | `p14` |
| 15 | proved with `Exhaustive` | `p15` |
| 16 | taken as a premise; corollary I needs the converse of A4 | `god_causes_all` |
| 17 | proved in part | `p17`, `only_god_free` |
| 18 | follows from P15 and P16 corollary I | `p15`, `god_causes_all` |
| 19 | not formalised | needs eternity |
| 20 | not formalised | needs identity of essence and existence |
| 21 | taken as a premise; demonstration not checked | `InfiniteFromInfinite` |
| 22 | same premise | `InfiniteFromInfinite` |
| 23 | not formalised | |
| 24 | not formalised | needs essence |
| 25 | needs the converse of A4 (existence only; essence not modelled) | `p25_needs_converse` |
| 26 | not formalised | |
| 27 | not formalised | |
| 28 | fits with P21 only given unending chains | `regress_p28`, `regress_follows_unending` |
| 29 | rests on P16 | `p33`, `series_contingent` |
| 30 | not formalised | needs intellect and truth |
| 31 | not formalised | needs intellect |
| 32 | proved for modes God causes | `only_god_free` |
| 33 | given a necessary nature, equivalent to its premise | `determines_iff_necessitarian` |
| 34 | not formalised | needs power and essence |
| 35 | not formalised | needs power |
| 36 | does not follow from the other premises used | `p36_fails` (without P16 or P34) |

24 propositions are addressed in some form and 12 are not formalised. The
Appendix is not covered.
