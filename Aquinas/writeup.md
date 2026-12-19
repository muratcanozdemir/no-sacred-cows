# Each and all: what a proof checker asks of Aquinas

## The question

Do the Five Ways reach a first mover, and one being? We wrote the steps in Lean, a language whose proofs are
checked by machine. A proof shows that a conclusion follows from stated
premises; a countermodel shows that it does not follow from *those* premises.
Neither says whether a premise is true, or badly translated. Many theorems are
very short: the content is in the premise.

## What we found

1. The regress steps assume what they need: that what acts in a series has its action from a first (`series_needs_derivation`, `derived_iff_acc`).
2. The third way passes from each thing's absence at some time to a time when all are absent (`shift_refutes_third_way`). With finitely many things and endless time the step holds (`finitely_many_perish`). Its second half needs moments that come one after another (`nothing_then_something_not_excluded`).
3. The fourth needs a maximum, which comparison does not supply (`degrees_refutes_maximum`).
4. The fifth passes from a director for each thing to one director of all (`directors_not_one`), and a first in every series is not one first (`first_not_unique`).
5. Five conclusions are not thereby five descriptions of one thing (`five_need_identification`).

## What is not ours

The shift in the third way, the assumed first and the identification gap are long known. See `literature.md`. We claim nothing as new.

## Limits

Only the body of one article is treated, in one translation, without the Latin, the parallel versions or the later questions, which argue for unity. Verdicts are one reading, not reviewed by a scholar.
