import Fragmentation.Roots

/-! What the seven roots are called, and what the count does not say.

The proofs in `Roots.lean` are arithmetic on the table. Calling root 0 "righteousness reckoned,
not made" is a premise: it identifies the atoms it expresses as one principle. Each identification
below is named, with the text that links the atoms, or says that none was read.

* `ext` (root 0): `forensic`, `faithAlone`, `certain` and, negated, `meritAfter`. Westminster
  XI.1–2 and XVI.5, Wesley sermon 5 IV.5, Epitome III.6: justification is a reckoning from
  outside, so nothing of one's own is added to it, and certainty rests on what is outside one.
* `mono` (root 1): `willPassive`, `unconditional` and, negated, `foreseenFaith`. Westminster IX.3,
  X.2, Solid Declaration XI.88: the will contributes nothing, so election cannot follow what the
  will does.
* `decree` (root 2, negated): `canFall`, `necessary`, `confersByAct`, `essence`, and
  `signAndSeal`. Westminster XVII.2 ("the immutability of the decree of election") and XXVIII.6
  ("not so inseparably annexed"). The link is the Reformed texts' own.
* `signs` (root 3): `givesToFaith`. Only Zwingli denies it.
* `count` (root 4): `relationsOnly`, `oneCause`: how causes are counted among the persons
  (`Trinity/Origin.lean`).
* `spiritual` (root 5, negated): `bodyAtAltar`, `byMouth`, `unbelievers`, `literal`. Belgic 35,
  Westminster XXIX.7, Methodist Article XVIII: the body is received spiritually, by faith.
* `profession` (root 6): `infantsBaptized`. Second London Confession 29.2: only those who
  profess faith are baptized. No other atom in the table moves with it.

No text read links `breadRemains`, `persistsAfterUse` or `scriptureSuffices` to any root: they
move with root 0 on the traditions read, and that is all. -/

namespace Fragmentation
open Tradition

/-- The atoms for which a text read links the atom to the principle of its root. -/
def bridged : Atom → Bool
  | .breadRemains | .persists | .scriptureSuffices => false
  | _ => true

def residue : List Atom := allA.filter (!bridged ·)

theorem residue_is : residue = [.breadRemains, .persists, .scriptureSuffices] := by
  decide

/-- The seven pairwise incompatible atoms all have a text linking them to their root, so the
lower bound does not rest on those without one. -/
theorem clique_bridged : clique.all bridged = true := by decide

/-- The rule of faith is not the will in conversion under another name: the Wesleyan holds that
scripture suffices and that the will is not passive. -/
theorem scripture_not_will :
    Compat .scriptureSuffices .willPassive = false := by decide

/-- It does move exactly with root 0, on every tradition where it is read. No text read says
that one follows from the other. -/
theorem scripture_with_reckoning : Expresses (root 0) false .scriptureSuffices :=
  seven_suffice .scriptureSuffices

end Fragmentation
