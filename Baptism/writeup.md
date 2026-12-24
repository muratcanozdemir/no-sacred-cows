# Baptism: first results

Four questions, tried on the texts in `literature.md`, which are primary only. Each
result is only as good as the way the sentences are put into Lean, and no theologian has
reviewed it.

### What does baptism give, and what has faith to do with it? (`Baptism/Efficacy.lean`)

| Question | Result | Theorem |
|---|---|---|
| Baptism gives to the unobstructed (Trent), the benefit needs own faith (Small Catechism), infants lack it (Trent XIII), an infant is baptized unobstructed | cannot all hold | `tetrad_inconsistent` |
| Without own faith (Trent) | consistent | `drop_only_by_faith` |
| Without “infants lack faith” (Dositheus 16) | consistent | `drop_infant_no_faith` |
| Without “baptism confers” (Westminster XXVIII.5–6) | consistent | `drop_confers` |
| Without baptizing infants (Second London 29.2) | consistent | `drop_infant_clear` |
| An obstacle is a sin of one's own and infants have none (Cyprian 58) | no infant has an obstacle | `infant_clear_if_obstacle_is_own_sin` |
| An infant carries an obstacle | consistent, needs a premise Trent does not give | `obex_exit` |

**Verdict: needs a premise.** Which sentence to give up is not decided by the proofs.

### Is it necessary, and when? (`Baptism/Faith.lean`)

| Question | Result | Theorem |
|---|---|---|
| Necessity (Trent V, Dositheus 16, Augsburg IX) | a saved infant is baptized | `saved_infant_baptized`, `unbaptized_not_saved` |
| Westminster XXVIII.5 | consistent with a saved, unbaptized person | `reformed_denies_necessity` |
| Baptism forgives the sins before it and is once (Tertullian) | later is better | `later_baptism_smaller_residue`, `last_moment_clean` |
| Death after the delayed baptism | delay never worse | `delay_not_worse_if_alive` |
| Death before it, with a loss larger than the sins | baptism at birth strictly better | `delay_loses_if_death_first`, `delay_depends_on_death_time` |

**Verdict: needs a premise.** Tertullian's counsel holds if death time is known or dying
unbaptized is not a loss beyond the sins; with necessity and an unknown death it does not.

### When is a baptism valid? (`Baptism/Validity.lean`)

| Question | Result | Theorem |
|---|---|---|
| Trent: water, form, intention; the minister's sin irrelevant | validity does not depend on his state | `sin_irrelevant` |
| A heretic with water, form and intention | valid for Trent, not for Dositheus's lay baptizer | `heretic_split`, `dositheus_stronger` |
| Westminster XXVIII.2 against Trent | each has an act the other does not accept | `westminster_trent_differ` |

**Verdict: needs a premise.** Whether the two disagree depends on reading Dositheus's rule as
covering a heretical baptizer, which is a premise.

### Where the traditions part (`Baptism/Traditions.lean`)

The bundles are our reading. Catholic and Reformed, Lutheran and Reformed, and Reformed and
Orthodox cannot be held together (`catholic_reformed_clash`, `lutheran_reformed_clash`,
`reformed_orthodox_clash`): the Reformed bundle denies what the others assert, on whether the
act confers and on necessity. Catholic and Orthodox clash only under a named identification
(`catholic_orthodox_clash`, `catholic_orthodox_compatible_without_ident`). Lutheran and
Orthodox are consistent (`lutheran_orthodox_compatible`). The Baptist
and Reformed bundles cannot be held together, on infant baptism (`baptist_reformed_clash`).

## Limits

The Large Catechism, Calvin, Augustine and Cyprian on heretical
baptism were not read, and no Latin, Greek or German was. The models say nothing about the
mode of baptism, the Spirit, desire, or sin after baptism beyond a count.
