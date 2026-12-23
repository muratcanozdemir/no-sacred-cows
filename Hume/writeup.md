# Of induction and the rest: what a proof checker asks of Hume

## The question

Hume asks what entitles us to expect the future to resemble the past, and
answers that no reasoning does. I wrote the arguments of *An Enquiry concerning
Human Understanding*, all twelve sections, in Lean, a language whose proofs are
checked by machine, to see what each has to assume.

The test does not show whether Hume is right. It shows what has to be assumed
for a conclusion to follow, in one translation of his words into logic. Unlike
Spinoza, Hume does not number his arguments or say which rest on which, so the
division into 75 arguments is mine. It accounts for all 132 paragraphs, and each
argument quotes the text it stands on.

## How to read a result

- **A proof** shows that a conclusion follows from the stated premises.
- **A countermodel** is a small made-up world where the premises hold and the
  conclusion fails. It shows that the conclusion does not follow from *those*
  premises.
- Neither says anything about premises left out, or badly translated.

Many of the proofs are very short. Hume's arguments are mostly short too: the
work is in seeing which premise each one needs.

## The verdicts

| Follows | Needs a premise | Restates | Fails as written | Not proved |
|---|---|---|---|---|
| 15 | 35 | 4 | 14 | 7 |

## The *Treatise* and the *Dialogues*

Two texts beside the *Enquiry* sharpen three of its arguments. The *Treatise*
(1.3.6) states the circle in one sentence and adds a regress of powers; both are
modelled. From experience alone the principle of uniformity is never reached, a
prior helps only with a rule from prior to principle, and a regress with no
stopping level grounds nothing. The *Treatise* (1.3.14) argues necessity into
the mind from the independence of instances: repetition adds nothing to the
objects and everything to the mind's determination, if the instances are
independent. In the *Dialogues* (Part II) Philo grades analogy by likeness. How
much likeness licenses an inference is a demand that the cases do not fix, and
the universe has no record of worlds formed.

## Induction

The first horn is safe: any past can be continued either way (`H4.a7`), so no
demonstration from the past fixes the next case.

The second horn says an argument from experience would go in a circle. It does,
if every such argument rests on uniformity. Peter Millican has pointed out what
this leaves out: probability reckoned *before* experience. Whether that helps
depends on which probability.

- Make every run of outcomes equally likely. The past teaches nothing
  (`H4.a8_sequences`). Hume is right.
- Make every proportion of successes equally likely. After `n` successes, the
  next is `n+1` to 1 (`H4.a8_needs_no_apriori`). The past counts, and no
  principle was learned from experience.

So the sceptical conclusion needs a further premise: reason gives no prior that
favours uniformity. Both priors are ways of being indifferent, and they disagree.
Hume's own account of chance (§6) assigns equal probability to the faces of a
die before any throw, which is an assignment of this kind.

Other ways out do no better without a further premise. Samples of ten from a
population of twenty mostly match it, whatever it is like
(`H4.a8_most_samples_match`, the idea of Williams and Stove), yet with a suitable
prior a sample in hand is probably one that does not (`H4.a8_needs_prior`).
Saying there is no single Uniformity Principle turns the circle into a regress
(`H4.a8_regress`).

The principle itself needs care. That whatever has held will go on holding is
inconsistent (`H4.a8_needs_restriction`, Goodman's point). It must say in which
respects, and Hume does not.

One sentence does not survive: that reason would conclude as much from one
instance as from a hundred. The second prior concludes more from a hundred.

## Ideas

The Copy Principle, that every idea copies an impression, has a counterexample
in Hume's own hand: the shade of blue never seen but imagined. He keeps the
principle and, in the next paragraph, turns it into a test for empty words. The
test needs the principle without exceptions.

The mind, Hume says, compounds, transposes, augments and diminishes what sense
gives it, and adds no material. Only compounding plainly adds none. A higher
degree than any met is new unless degrees are not material
(`H2.a2_needs_no_new_degree`). Locke's answer, that enlarging is compounding of
ideas of one kind, fits numbers better than shades.

## Cause, liberty

That no power is seen in any single instance follows at once if seeing a power
means being able to foresee its effect. The two definitions of cause, by
constant conjunction and by the mind's expectation, pick out different pairs:
a regularity nobody has seen, and a habit formed on a run that later breaks.

That liberty is the power to do as one chooses can be true of someone who could
not have chosen otherwise, so the old dispute is not shown to be verbal. The
argument that blame needs necessity shows only that it needs acts to depend on
character.

## Miracles

"No testimony is sufficient to establish a miracle, unless ... its falsehood
would be more miraculous." Said of one report, this is trivial, as Earman
argues. Said of a kind of witness who errs at a fixed rate, it is exactly right
for a yes-or-no question (`H10.a5_type`). In general it is enough to make a
report credible (`H10.a5_sufficient`) but not needed. A lottery shows it: a paper wrong
one time in ten is still to be believed when it names number 79 out of a
thousand (`H10.a5_refutes_maxim`). The point is Millican's and, before him,
Price's.

## What is not claimed

Nothing here is claimed as new. The literature was surveyed briefly, and several
main works were not read (`literature.md`). No Hume scholar has reviewed the
translation into Lean.
