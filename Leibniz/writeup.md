# Without windows: what a proof checker asks of Leibniz

## The question

What has to be assumed to get from "there are compounds" to simple substances
that mirror the universe, a God who exists and the best of worlds? I wrote the
arguments of the *Monadology* in Lean, a language whose proofs are checked by
machine.

This does not show whether Leibniz is right. It shows what has to be assumed for
a conclusion to follow, in one translation of his words. The division into 53
arguments is mine. With the sections listed as carrying none, it accounts for all
90.

## How to read a result

- **A proof** shows that a conclusion follows from the stated premises.
- **A countermodel** is a small made-up situation where the premises hold and the
  conclusion fails. It shows that the conclusion does not follow from *those*
  premises.
- Neither says anything about premises left out, or badly translated.

Many theorems are very short. A short proof means that once the premise is
written down there is little left to do; the content is in the premise.

## Where it turns

- **Simples** (`units_without_last_part`). Compounds give simples only if
  borrowed reality ends somewhere. That need not be an end of dividing: every
  portion can be divided again and still rest on units that are no part of it.
- **No two alike** (`identity_of_indiscernibles_iff`,
  `mirroring_allows_twins`). It holds just when the universe has no symmetry.
  Each monad mirroring all the others does not give that.
- **Mirroring** (`Monad.mirrors`, `isolated_need_not_mirror`). A monad with no
  windows that keeps step with a universe must differ for every difference in it,
  if every difference sooner or later reaches it.
- **Reading everything** (`reading_all_needs_no_cancelling`). Being affected by
  every motion is not enough: effects can add up alike.
- **Contingency** (`prevails_unprovable`, `each_inclination_provable`). A
  predicate that no finite part of a concept settles has no finite proof. Each
  single constituent still has one.
- **The necessary reason** (`necessary_reason_refutes_contingency`). What a
  necessary and sufficient reason explains is necessary.
- **God's possibility** (`god_possible_iff_nothing_excludes`). It comes to the
  same as there being nothing incompatible among positive natures.
- **A second way to God** (`necessary_being_from_any_possible`,
  `second_way_needs_the_line_to_end`). Leibniz also argues that if a being of
  itself were impossible nothing would be possible. That needs no compatible
  perfections, but it needs the line of borrowed being to end.
- **Expression and matter** (`body_divided_without_end`). A body that expresses
  endlessly divided matter part by part is divided without end.
- **Memory** (`every_expectation_can_fail`). Whatever rule expectation follows,
  some course of events makes it wrong every day.
- **The best** (`best_needs_maximum`, `tie_no_reason`). With no best, or two, no
  world has a reason to be chosen.
- **The soul and conservation** (`conservation_not_determination`). Total force
  and direction can be conserved in more than one outcome.
- **Each and all** (`best_whole_not_best_part`). The best whole need not be best
  for each.

- **Best by one measure** (`best_needs_one_measure`). In the essay on the ultimate
  origination the world that exists is the one with the most essence; with variety
  and order as two measures, as in the Monadology, no world need beat every other.
- **Moral and physical perfection** (`most_reality_needs_moral_identification`). That
  the world of most reality is the one of most joy rests on identifying moral
  perfection with the reality of minds; a world can have most reality and least joy.

## What was known

The main difficulties are old, several of them Leibniz's own; `literature.md`
says whose.

## Limits

The text is Latta's translation, from a transcription not collated with the
printed book; the French was read. The *Theodicy* was read only in the sections
the margins cite and a few others. The models are small. Those named above are
built from how something behaves or from counting. Many of the others only show
that a premise does not follow by logic.
