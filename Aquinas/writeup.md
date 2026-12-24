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
6. Aquinas himself separates the regress that is impossible, causes each needed now, from the one that is not, generators each begotten by an earlier one (`per_accidens_regress_not_excluded`). Of the three reasons in the *Contra Gentiles* against an endless series of movers, the first takes infinitely many bodies for an infinite body, which needs a least size (`infinitely_many_bodies_finite_body_needs_least_size`); the third, that all would be instrumental, breaks no stated rule unless action has a source (`instrumental_regress_needs_source`).
7. The governance argument of the *Contra Gentiles* is met by contrary tendencies that settle into one order from any start (`order_without_governor_needs_governor`); the premise that order needs a governor is then the claim that the tendencies are themselves directed.
8. *De ente* 4 argues from what can be understood without knowing it exists to a first that is existence only. The first step needs that whatever belongs to an essence is grasped in grasping it (`real_distinction_needs_transparency`); the uniqueness of pure being needs that a nature is multiplied only by difference, matter or reception (`uniqueness_needs_only_three_ways`); and the causal step, that what is not from its nature is from another, leaves out what is merely there and needs the denial to be of an efficient cause only (`brute_existence_needs_cause`, `formal_ground_needs_efficient_only`).

## What is not ours

The shift in the third way, the assumed first and the identification gap are long known, as is Aquinas's distinction of the two regresses. See `literature.md`. We claim nothing as new.

## Limits

The body of one article is treated, with the regress in I.46 and *Contra Gentiles* I.13 and the argument of *De ente* 4, in translations checked against the Latin; the later questions on unity, and the commentaries, are not. Verdicts are one reading, not reviewed by a scholar.
