# The Trinity: first results

Two questions, tried on the texts in `literature.md`. Each
result is only as good as the way the sentences are put into Lean, and no
theologian has reviewed it.

### Does the Spirit proceed from the Son? (`Trinity/Origin.lean`)

Latin: Aquinas, *Summa* I q.36 a.2. Greek: Photios, *Mystagogy* §§32–64, and the
*Tomus* of 1285, items 3–8.

| Question | Result | Theorem |
|---|---|---|
| Distinct persons, opposition required, Son not from Spirit | the Spirit is from the Son | `filioque_follows` |
| Without denying the Son is from the Spirit | one is from the other, and not which | `either_way`, `either_way_needs_denial` |
| One cause per person, Spirit from the Father | the Spirit is not from the Son | `unique_cause_denies_filioque` |
| Both the Latin premises and one cause per person | cannot hold | `latin_greek_exclusive` |
| Greek and Latin models | each consistent | `greek_consistent`, `latin_consistent` |
| One cause per person, one principle per person | the first gives the second; the Latin model has the second only | `unique_cause_gives_principle`, `latin_not_unique_cause` |
| Causation by the common nature (*Tomus* 8) | the Spirit causes itself | `nature_ground_absurd` |

**Verdict: needs a premise.** The two sides part on what is counted as a cause.
Counted by person (Photios §§45, 63; *Tomus* 7), the filioque is excluded. Counted
by principle (Florence), the Father and the Son are one, and it is not. Which unit
is right is not a matter for the proofs. Aquinas's own premise, that persons
differ only by opposed relations, is the other disputed point: the Greek model
satisfies every other premise and tells the persons apart by a mark each
(Gregory, Or. 31.9), without it.

*Tomus* 8 is proved. A Latin who grounds causation in the nature is refuted by it;
Aquinas does not, since his ground is the opposition of relations.

### Can three persons each be the one God? (`Trinity/Identity.lean`)

| Question | Result | Theorem |
|---|---|---|
| Each person God, counted by person | three gods | `counted_by_person_is_three` |
| The same, counted by the one nature | one God, three persons | `counted_by_nature_is_one` |
| Each person is the reality, “is” is identity | inconsistent | `lombard_identity_inconsistent` |
| Each person is the reality, none is another | “is” is not an equivalence | `creedal_is_not_equivalence` |
| A “same divinity” that is not “same person” | fails Leibniz's law; consistent | `same_divinity_not_leibnizian`, `relative_consistent` |
| Lombard against the sentence condemned in Joachim | clear | `lombard_clear` |
| Social reading with “is” as identity | falls under | `collective_identity_falls_under` |
| Social reading alone | left open | `collective_alone_open` |

**Verdict: needs a premise.** The creeds do not say what “is” means or what is
counted. The *Quicumque* counts the predicates by one thing and the persons by
another; the models say what that comes to. Whether Lateran IV's condemnation
reaches the social reading depends on whether “is” is identity.

**Not proved:** that any particular modern account (relative identity,
constitution) is what a council or Aquinas meant. None of that literature was
read. Aquinas I.28.3 ad 1 says only that identity with a third licenses identity
between two when it is real and logical.
