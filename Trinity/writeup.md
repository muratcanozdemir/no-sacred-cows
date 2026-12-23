# The Trinity: first results

Two questions, tried on the texts in `literature.md`. Each result is only as good
as the way the sentences are put into Lean, and no theologian has reviewed it.

### Does the Spirit proceed from the Son? (`Trinity/Origin.lean`)

Aquinas, *Summa* I q.36 a.2: persons are distinguished only by relations; a
relation distinguishes only if opposed; the only opposed relations in God are
those of origin; so the Son and the Spirit are related by origin, and “no one
says” the Son is from the Spirit.

| Question | Result | Theorem |
|---|---|---|
| Distinct persons, opposition required, Son not from Spirit | the Spirit is from the Son | `filioque_follows` |
| What is said of the Father | not used | `filioque_without_father_premises` |
| Without denying the Son is from the Spirit | one is from the other | `either_way` |
| Strong monarchy and the opposition premise | cannot both hold | `monarchy_excludes_opposition` |
| Strong monarchy | the Spirit is not from the Son | `strong_monarchy_denies_filioque` |
| Greek and Latin models | each consistent | `greek_consistent`, `latin_consistent` |
| Weak monarchy | fits the Latin model; the strong one does not | `latin_weak_monarchy`, `latin_not_strong` |

**Verdict: needs a premise.** The disagreement is one premise: that distinct
persons differ only by opposed relations of origin (Aquinas, I.28.3 and I.36.2).
The Greek position, as the 1995 document reports it, is that the Father alone is
the *aitia* of Son and Spirit. Read strongly (everything from anyone is
immediately from the Father) it contradicts the Latin premise. Read weakly
(ultimate source) it does not. The document's request that the filioque not
contradict the monarchy is met only by the weak reading. That is our
identification, and it is a premise.

The Greek position is taken at second hand. No Orthodox text was read, and the
result says what follows from the Catholic account of it.

### Can three persons each be the one God? (`Trinity/Identity.lean`)

| Question | Result | Theorem |
|---|---|---|
| Each person is the reality, “is” is identity | inconsistent | `lombard_identity_inconsistent` |
| Each person is the reality, none is another | “is” is not an equivalence | `creedal_is_not_equivalence` |
| Relative identity (Geach, via Molto) | the relation fails Leibniz's law; consistent | `same_divinity_not_leibnizian`, `relative_consistent` |
| Lombard against the sentence condemned in Joachim | clear | `lombard_clear` |
| Social reading with “is” as identity | falls under | `collective_identity_falls_under` |
| Social reading alone | left open | `collective_alone_open` |

**Verdict: needs a premise.** The creeds do not say what “is” means. Lateran IV
says each person is the one reality and rejects a merely collective unity; it
does not say that “is” is not identity, but the first theorem shows it cannot be.
Whether the council's condemnation reaches the social reading depends on whether
“is” is identity.

Nothing new is claimed on the logical problem: the options are those in the
literature (Molto, Branson, Brower and Rea, van Inwagen), which were read
second hand. What the models add is the check.

**Not proved:** that the relative-identity or constitution readings are
Aquinas's own. Geach attributes the first to him; the text of I.28.3 ad 1 says
only that identity with a third licenses identity between two when it is real
and logical.
