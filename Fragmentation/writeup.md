# Why the traditions divide: first results

A question from the brief: is there a minimal set of premises that explains why the traditions
split? Made exact, on the documents read for the five doctrines. Each result is only as good as
the table of atoms (`Fragmentation/Table.lean`), and no theologian has reviewed it.

### The count (`Fragmentation/Roots.lean`)

There are 23 atoms on which two traditions' documents disagree, in justification, baptism, the
eucharist, predestination and the Trinity, and on whether
scripture suffices. A *root* is a yes or no for each tradition; it
*expresses* an atom if the atom's answer, wherever the documents give one, is the root's value or
its negation.

| Result | Theorem |
|---|---|
| Seven atoms, no two expressible by one root: faith alone, the will in conversion, loss of grace, the body on the altar, whether the supper gives the body to faith, the Latin counting of the persons, infant baptism | `clique_incompatible` |
| Any family of roots that expresses every atom has at least seven | `at_least_seven` |
| Seven roots express every atom | `seven_suffice`, `exactly_seven` |
| Every two of the seven positions are parted by some atom | `all_parted` |
| If an atom may be any combination of roots, three express every atom | `three_suffice_combined` |
| and two do not | `two_do_not` |

**Verdict: needs a premise.** The count of seven needs that each atom turns on exactly one
premise: it is one root or its negation. Without that, the number is three, because seven
positions that all differ can be told apart by three yes-or-no answers and not by two. Three
such answers are only labels; the seven are worth naming because each can be tied to texts.

### The count depends on who is included

Seven is the count for the seven positions read: seven patterns of dissent among these seven. It is
not a count of the premises that divide Christians. Leave a position out, drop the atoms on which the
rest then agree, and take one root for each atom that remains:

| Positions compared | Least number of roots | Theorem |
|---|---|---|
| All seven | 7 | `exactly_seven` |
| Without the Catholic | 6 | `without_cath` |
| Without the Lutheran | 5 | `without_luth` |
| Without the Reformed | 6 | `without_ref` |
| Without the Orthodox | 6 | `without_orth` |
| Without the Wesleyan | 5 | `without_wes` |
| Without the memorialist | 6 | `without_mem` |
| Without the Baptist | 6 | `without_bapt` |
| Without the memorialist and the Baptist | 5 | `without_mem_bapt` |
| Without the Orthodox, the memorialist and the Baptist | 4 | `without_orth_mem_bapt` |

A position not yet read could raise the count, as these show by running the other way.

### What the seven are called

| Root | Atoms it expresses | Texts |
|---|---|---|
| Righteousness reckoned, not made | forensic justification, faith alone, assurance, no merit | Westminster XI, XVI.5; Wesley sermon 5; Epitome III.6 |
| Conversion is God's alone | the will passive, election unconditional, not on foreseen faith | Westminster IX.3, X.2; Solid Declaration XI.88 |
| Grace is not tied to the means or lost (Reformed alone) | no loss of grace, assurance not of the essence, baptism not necessary and not conferring, sign and seal | Westminster XVII.2, XXVIII.6 |
| Signs give what they signify, to faith at least | the supper gives the body to faith (only Zwingli denies it) | Belgic 35, Westminster XXIX, Methodist Article XVIII |
| How causes are counted among the persons | persons differ by relation only; one cause for each person | Aquinas I.36.2; Photios; *Tomus* 1285 |
| The body is given spiritually only | not at the altar, not by the mouth, not to unbelievers, words not literal | Belgic 35, Westminster XXIX.7, Methodist Article XVIII |
| Infants are baptized (only the Baptist denies it) | infant baptism | Second London 29.2 against Westminster XXVIII.4 |

**Verdict: needs a premise.** Calling the atoms of one root a single principle is ours. The
proofs do not need it: the count of seven is on the table alone, and its seven incompatible atoms all
have a text linking them to their root.

### No single ladder (`not_a_ladder`, `cells_read`)

On the four roots that divide the western traditions, every cell is read from a document:

| | reckoned | God alone | grace not lost | spiritual only |
|---|---|---|---|---|
| Catholic, Orthodox | no | no | no | no |
| Wesleyan | yes | no | no | yes |
| Lutheran | yes | yes | no | no |
| Reformed | yes | yes | yes | yes |

Among these four the Reformed hold everything the others hold. The Wesleyan and the Lutheran each hold something the
other does not: Wesley's Articles give the body in the supper "only after a heavenly and spiritual
manner", with the Reformed, and the Lutheran confessions put it at the altar, while on conversion
it is the Lutheran who stands with the Reformed. The Catholic and the Orthodox differ on none of
the four.

The Baptist answers all four as the Reformed do, and the signs root too, and is parted from them
by infant baptism alone (`baptist_reformed`).

### The rule of faith (`scripture_not_will`, `scripture_with_reckoning`)

That scripture suffices is a separate matter from who converts the will: the Wesleyan holds the
first and denies that the will is passive. On the six traditions read it goes exactly with the
first root, reckoned righteousness. No text read says that either follows from the other.

**Verdict: needs a premise.**

### A decision tree (`Fragmentation/Tree.lean`)

Seven yes-or-no answers, one for each root, fit at most one of the seven positions
(`fits_unique`), and answers that fit a position reach it (`classify_complete`). A mixture no
document holds is not forced onto the nearest one (`classify_sound`,
`unreckoned_alone_unplaced`). It sorts only the positions read.

### What it does not say

- **Three atoms without a bridge.** That the bread remains, that the presence persists outside the
  use, and that scripture suffices move with the first root on the traditions read. No text read
  links them to it.
- **Atoms with one position.** Only atoms two traditions disagree on are in the table. Reprobation,
  the decree fixing all, heretic baptism and the Orthodox rule for the lay baptizer have one
  position in the documents read and are left out.

## Limits

- The count is a minimum on the documents read. A new cell can show that two atoms one root
  expressed cannot share it, so more reading can raise the number, and cannot lower it below seven for the same seven positions, so long as each atom turns on one root.
- Apart from infant baptism the Wesleyan and Baptist baptism cells are open. The Memorialist cells are Zwingli on the supper only, and the Trinitarian atoms Latin and Greek only. Catholic–Orthodox is the only
  Trinitarian split; the Protestant bundles are silent.
- Which atoms a tradition's bundle includes is our reading, and the table is kept in step with the
  bundles by theorems (`J_cath` and the others) in one direction only: the bundle gives the table's
  entry, not the other way.
- Nothing here says whether any of these teachings is true, or that the splits were caused by these
  premises.
