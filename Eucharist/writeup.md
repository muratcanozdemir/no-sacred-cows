# The Eucharist: first results

Four questions, tried on the texts in `literature.md`, which are primary only. Each
result is only as good as the way the sentences are put into Lean, and no
theologian has reviewed it. “Local presence” is a primitive relation in all the
models; nothing says how a body occupies a place.

### What do “this” and “is” say? (`Eucharist/Words.lean`)

Greek: Matthew 26:26. Latin: Aquinas III q.78 a.5. Lutheran: Epitome VII aff. 2.

| Question | Result | Theorem |
|---|---|---|
| “This” fixed, “is” identity, the words to make it true | impossible: one truth value at every time | `rigid_identity_not_effective`, `true_after_true_before` |
| “This” as what is under the species (Aquinas) | consistent, effective; “this bread is my body” false throughout | `role_reading_effective`, `bread_is_never_body` |
| “This” the bread, “is” a union or a sign that begins to hold | consistent, effective | `union_reading_effective` |

**Verdict: needs a premise.** Either “this” does not stand for one thing throughout
(Aquinas) or “is” is not identity (the Lutheran union, the sign of Heidelberg 78).

### Where is the body? (`Eucharist/Presence.lean`)

| Question | Result | Theorem |
|---|---|---|
| “Is” identity, the words true, the thing pointed at locally on the altar, the body locally in heaven, a body locally in one place | cannot all hold | `five_inconsistent`, `exit_list` |
| Without identity, with real presence | consistent (Lutheran union) | `exit_union` |
| Without identity, without real presence | consistent (Zwingli, Heidelberg 78) | `exit_sign` |
| The thing pointed at not locally on the altar | consistent (Aquinas III.76.5, Trent 13.1) | `exit_not_local` |
| A body in more than one place | consistent (Solid Declaration VII 103, Dositheus 17) | `exit_many_places` |
| The body not locally in heaven | consistent (Epitome VII negative 11) | `exit_not_enclosed` |

**Verdict: needs a premise.** Aquinas states the five-way conflict himself, as
objection 3 of III.75.1. What the models add is that each document's reply is one
of these doors and no more.

### Does the bread remain? (`Eucharist/Conversion.lean`)

| Question | Result | Theorem |
|---|---|---|
| Aquinas III.75.2: the body begins to be there; by motion or by conversion; not by motion; what is converted no longer remains | the bread does not remain | `bread_does_not_remain` |
| The same with the bread remaining | cannot all hold | `union_excluded` |
| The body does not begin to be there | the premises hold with the bread remaining | `no_new_presence_no_argument` |
| A third way of beginning to be present | consistent, with the bread remaining | `third_mode` |
| Every accident inheres in something that is there, the species remain, the bread is gone | cannot all hold | `species_need_a_subject` |
| The common law with an exception for what God sustains | consistent | `privilege_consistent` |
| The bread remains | consistent with the common law | `bread_stays_law_holds` |

**Verdict: needs a premise.** The proof that the bread does not remain is short, and
Trent's second canon is its conclusion. The Lutheran side denies the disjunction:
the Epitome (aff. 5, ground 4) and the Solid Declaration (VII 100) name a mode of
presence that neither moves a body nor converts anything. Aquinas himself says that
accidents without a subject need an exception to “the common law of nature”
(III.77.1 ad 1); that is what Solid Declaration VII 108 objects to.

### Where the traditions part (`Eucharist/Traditions.lean`)

Seven atoms, each cited to the documents. The bundles are our reading.

| Pair | Part on | Theorem |
|---|---|---|
| Catholic and Lutheran | the bread (Trent canon 2); presence outside the use (Trent canon 4, Solid Declaration VII 108) | `catholic_lutheran_clash`, `catholic_lutheran_persistence` |
| Lutheran and Reformed | the body on the altar, the mouth, the unbelievers, the literal words | `lutheran_reformed_differ` |
| Orthodox, Lutheran, Reformed | the bread | `lutheran_orthodox_clash`, `orthodox_reformed_clash` |
| Reformed and memorialist | whether the supper gives the body to faith | `reformed_memorialist_clash` |
| Catholic and Orthodox | none, on the atoms read | `catholic_orthodox_compatible` |

The Wesleyan bundle (Methodist Articles XVI and XVIII) keeps the bread, denies the body on the
altar and by the mouth, and gives it to faith.

Each bundle is consistent (`all_consistent`).

**Not proved:** that Catholic and Orthodox agree. The Orthodox side is two texts,
the Lutheran account of the body's presence rests on a Christology that was not read
(Solid Declaration VIII), and the Catholic account of who receives (Aquinas III q.80)
was not read. The atoms do not separate Zwingli from Calvin except on one.
