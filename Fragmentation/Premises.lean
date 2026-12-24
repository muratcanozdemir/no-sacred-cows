import Fragmentation.Roots

/-! What the five roots are called, and what the count does not say.

The proofs in `Roots.lean` are arithmetic on the table. Calling root 0 "righteousness reckoned,
not made" is a premise: it identifies the atoms it expresses as one principle. Each identification
below is named, with the text that links the atoms, or says that none was read.

* `ext` (root 0): `forensic`, `faithAlone`, `certain` and, negated, `meritAfter`. Westminster
  XI.1–2 and XVI.5, Wesley sermon 5 IV.5, Epitome III.6: justification is a reckoning from
  outside, so nothing of one's own is added to it, and certainty rests on what is outside one.
* `mono` (root 1): `willPassive`, `unconditional` and, negated, `foreseenFaith`. Westminster IX.3,
  X.2, Solid Declaration XI.88: the will contributes nothing, so election cannot follow what the
  will does.
* `decree` (root 2, negated): `canFall`, `necessary`, `bodyAtAltar`, `byMouth`, `literal`,
  `unbelievers`, `confersByAct`, `essence`, and `signAndSeal`: the Reformed alone deny that the
  gift is tied to the outward means or to one's standing. Westminster XVII.2 ("the immutability of
  the decree of election") and XXVIII.6 ("not so inseparably annexed"). The link is the Reformed
  texts' own; the others hold the denial of it.
* `signs` (root 3): `givesToFaith`. Only Zwingli denies it.
* `count` (root 4): `relationsOnly`, `oneCause`: how causes are counted among the persons
  (`Trinity/Origin.lean`).

No text read links `breadRemains` or `persistsAfterUse` to any root: they move with roots 1 and 0
on the traditions read, and that is all. -/

namespace Fragmentation
open Tradition

/-- The atoms for which a text read links the atom to the principle of its root. -/
def bridged : Atom → Bool
  | .breadRemains | .persists => false
  | _ => true

def residue : List Atom := allA.filter (!bridged ·)

theorem residue_is : residue = [.persists, .breadRemains] ∨ residue = [.breadRemains, .persists] := by
  decide

/-- The five pairwise incompatible atoms all have a text linking them to their root, so the
lower bound does not rest on the two without one. -/
theorem clique_bridged : clique.all bridged = true := by decide

/-- A premise, not read from any text here: the commonly stated positions on the authority of
church tradition beyond scripture. Catholic and Orthodox hold it, Lutheran and Reformed do not;
the Wesleyan position is not known from the sermons read. -/
def authority : Tradition → Option Bool
  | cath => some true | orth => some true | luth => some false | ref => some false
  | _ => none

/-- On the four traditions where it is stated, authority is exactly the denial of root 1. The
table cannot tell the two apart; a tradition holding one without the other would. The only
candidate in the table is the Wesleyan, for whom the authority position is not read. -/
theorem authority_not_separable_from_mono :
    ∀ t, authority t ≠ none → authority t = some (!(root 1 t)) := by
  intro t; cases t <;> simp [authority, root]

end Fragmentation
