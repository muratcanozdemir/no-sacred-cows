# Why the traditions divide: first results

A question from the brief: is there a minimal set of premises that explains why the traditions
split? Made exact, on the documents read for the five doctrines. Each result is only as good as
the table of atoms (`Fragmentation/Table.lean`), and no theologian has reviewed it.

### The count (`Fragmentation/Roots.lean`)

There are 21 atoms on which two traditions' documents disagree, in justification, baptism, the
eucharist, predestination and the Trinity. A *root* is a yes or no for each tradition; it
*expresses* an atom if the atom's answer, wherever the documents give one, is the root's value or
its negation.

| Result | Theorem |
|---|---|
| Five atoms, no two expressible by one root: faith alone, the will in conversion, loss of grace, whether the supper gives the body to faith, the Latin counting of the persons | `clique_incompatible` |
| Any family of roots that expresses every atom has at least five | `at_least_five` |
| Five roots express every atom | `five_suffice`, `exactly_five` |

**Verdict: proved, on the table.** At least five independent premises are needed, and five are
enough.

### What the five are called

| Root | Atoms it expresses | Texts |
|---|---|---|
| Righteousness reckoned, not made | forensic justification, faith alone, assurance, no merit | Westminster XI, XVI.5; Wesley sermon 5; Epitome III.6 |
| Conversion is God's alone | the will passive, election unconditional, not on foreseen faith | Westminster IX.3, X.2; Solid Declaration XI.88 |
| The gift follows the decree, not the outward means (Reformed alone) | no loss of grace, baptism not necessary, body not at the altar, not by the mouth, words not literal, sign and seal | Westminster XVII.2, XXVIII.6 |
| Signs give what they signify, to faith at least | the supper gives the body to faith (only Zwingli denies it) | Belgic 35, Westminster XXIX |
| How causes are counted among the persons | persons differ by relation only; one cause for each person | Aquinas I.36.2; Photios; *Tomus* 1285 |

**Verdict: needs a premise.** Calling the atoms of one root a single principle is ours. The
proofs do not need it: the count of five is on the table alone, and its five incompatible atoms all
have a text linking them to their root.

### The shape (`chain`, `cells_read`)

On the first three roots each tradition holds all those held by the one before it, and every cell is
read from a document, not chosen:

| | reckoned | God alone | follows the decree |
|---|---|---|---|
| Catholic, Orthodox | no | no | no |
| Wesleyan | yes | no | no |
| Lutheran | yes | yes | no |
| Reformed | yes | yes | yes |

The Reformation divisions are a ladder. The Wesleyan holds the first rung without the second, the
Lutheran the first two without the third, the Reformed all three; no tradition read holds a higher
rung without the lower. The Catholic and the Orthodox differ from each other on none of the three,
and on the fifth root only (Latin and Greek counting). The Trinitarian root cuts across the others:
nothing else in the table moves with it.

### What it does not say

- **Authority.** On the four traditions where the position is commonly stated, authority of
  tradition is exactly the denial of the second root (`authority_not_separable_from_mono`).
  Whether it is a further root, the same root, or the cause of the second, the table cannot say.
  The Wesleyan authority position was not read and is the one case that could tell them apart.
- **Two atoms without a bridge.** That the bread remains, and that the presence persists outside
  the use, move with the first and second roots on the traditions read. No text read links them.
- **Atoms with one position.** Only atoms two traditions disagree on are in the table. Reprobation,
  the decree fixing all, heretic baptism and the Orthodox rule for the lay baptizer have one
  position in the documents read and are left out.

## Limits

- The count is a minimum on the documents read. A new cell can show that two atoms one root
  expressed cannot share it, so more reading can raise the number, and cannot lower it below five.
- The Wesleyan cells are the sermons on justification only, the Memorialist cells Zwingli on the
  supper only, and the Trinitarian atoms Latin and Greek only. Catholic–Orthodox is the only
  Trinitarian split; the Protestant bundles are silent.
- Which atoms a tradition's bundle includes is our reading, and the table is kept in step with the
  bundles by theorems (`J_cath` and the others) in one direction only: the bundle gives the table's
  entry, not the other way.
- Nothing here says whether any of these teachings is true, or that the splits were caused by these
  premises.
