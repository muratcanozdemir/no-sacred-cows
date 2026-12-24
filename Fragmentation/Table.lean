import Justification.Traditions
import Baptism.Traditions
import Eucharist.Traditions
import Predestination.Traditions

/-! The atoms on which the traditions split, and what each tradition says of them.

Each atom is one `Prop` field of a doctrine's `Doctrine` structure (`Justification`, `Baptism`,
`Eucharist`, `Predestination`), the one premise on the rule of faith (below), or one of the two
Trinitarian premises of `Trinity/Origin.lean`
(the Latin "persons differ only by opposed relations" and the Greek "one cause for each
person"; there the Latin and Greek sides are the Catholic and Orthodox here, and the Protestant
bundles say nothing of it in the texts read). A tradition's sign is `some true` if its bundle
asserts the atom, `some false` if its bundle denies it, `none` if the texts read leave it open.
The table keeps only atoms on which two traditions disagree, so every row is a split.

Traditions: Catholic, Lutheran, Reformed, Orthodox, Wesleyan, and
Memorialist (Zwingli, eucharist only), Baptist (Second London Confession). The table is checked against the bundles in
`entry_of_J_catholic` and the lemmas after it. -/

namespace Fragmentation

inductive Tradition | cath | luth | ref | orth | wes | mem | bapt
  deriving DecidableEq, BEq, Repr

def allT : List Tradition := [.cath, .luth, .ref, .orth, .wes, .mem, .bapt]

inductive Atom
  | forensic | faithAlone | meritAfter | willPassive | canFall | certain | essence
  | confersByAct | signAndSeal | necessary
  | breadRemains | bodyAtAltar | byMouth | unbelievers | persists | literal | givesToFaith
  | unconditional | foreseenFaith
  | relationsOnly | oneCause
  | scriptureSuffices | infantsBaptized
  deriving DecidableEq, BEq, Repr

def allA : List Atom :=
  [.forensic, .faithAlone, .meritAfter, .willPassive, .canFall, .certain, .essence,
   .confersByAct, .signAndSeal, .necessary,
   .breadRemains, .bodyAtAltar, .byMouth, .unbelievers, .persists, .literal, .givesToFaith,
   .unconditional, .foreseenFaith, .relationsOnly, .oneCause, .scriptureSuffices, .infantsBaptized]

open Tradition in
/-- What each tradition says of each atom. -/
def Atom.row : Atom → List (Tradition × Bool)
  | .forensic => [(cath, false), (luth, true), (ref, true), (wes, true), (bapt, true)]
  | .faithAlone => [(cath, false), (luth, true), (ref, true), (orth, false), (wes, true), (bapt, true)]
  | .meritAfter => [(cath, true), (luth, false), (ref, false), (orth, true), (bapt, false)]
  | .willPassive => [(cath, false), (luth, true), (ref, true), (orth, false), (wes, false), (bapt, true)]
  | .canFall => [(cath, true), (luth, true), (ref, false), (orth, true), (wes, true), (bapt, false)]
  | .certain => [(cath, false), (luth, true), (ref, true), (wes, true), (bapt, true)]
  | .essence => [(ref, false), (wes, true), (bapt, false)]
  | .confersByAct => [(cath, true), (ref, false), (orth, true)]
  | .signAndSeal => [(cath, false), (luth, false), (ref, true), (orth, false)]
  | .necessary => [(cath, true), (luth, true), (ref, false), (orth, true)]
  | .breadRemains => [(cath, false), (luth, true), (ref, true), (orth, false), (mem, true), (wes, true), (bapt, true)]
  | .bodyAtAltar => [(cath, true), (luth, true), (ref, false), (orth, true), (mem, false), (wes, false), (bapt, false)]
  | .byMouth => [(cath, true), (luth, true), (ref, false), (orth, true), (mem, false), (wes, false), (bapt, false)]
  | .unbelievers => [(luth, true), (ref, false), (orth, true), (wes, false), (bapt, false)]
  | .persists => [(cath, true), (luth, false), (ref, false), (orth, true), (bapt, false)]
  | .literal => [(cath, true), (luth, true), (ref, false), (orth, true), (mem, false), (bapt, false)]
  | .givesToFaith => [(cath, true), (luth, true), (ref, true), (orth, true), (mem, false), (wes, true), (bapt, true)]
  | .unconditional => [(luth, true), (ref, true), (orth, false), (bapt, true)]
  | .foreseenFaith => [(luth, false), (ref, false), (orth, true), (bapt, false)]
  | .relationsOnly => [(cath, true), (orth, false)]
  | .oneCause => [(cath, false), (orth, true)]
  | .scriptureSuffices => [(cath, false), (luth, true), (ref, true), (orth, false), (wes, true), (bapt, true)]
  | .infantsBaptized => [(cath, true), (luth, true), (ref, true), (orth, true), (wes, true),
      (bapt, false)]

def sign (t : Tradition) (a : Atom) : Option Bool :=
  (a.row.find? (fun p => decide (p.1 = t))).map (·.2)

/-- Every atom is a real split: some tradition says yes and some says no. -/
def Splits (a : Atom) : Bool :=
  a.row.any (·.2 = true) && a.row.any (·.2 = false)

theorem all_split : allA.all Splits = true := by decide

/-- Every atom is listed. -/
theorem allA_complete (a : Atom) : a ∈ allA := by cases a <;> simp [allA]

/-! ### The table against the bundles

For each tradition and doctrine, the bundle entails the table's entry for every atom of that
doctrine. -/

open Tradition

def jval (a : Atom) (d : Justification.Traditions.Doctrine) : Prop :=
  match a with
  | .forensic => d.forensic | .faithAlone => d.faithAlone | .meritAfter => d.meritAfter
  | .willPassive => d.willPassive | .canFall => d.canFall | .certain => d.certainOfGrace
  | .essence => d.assuranceOfEssence | _ => False

def isJ : Atom → Bool
  | .forensic | .faithAlone | .meritAfter | .willPassive | .canFall | .certain | .essence => true
  | _ => false

def bval (a : Atom) (d : Baptism.Traditions.Doctrine) : Prop :=
  match a with
  | .confersByAct => d.confersByAct | .signAndSeal => d.signAndSeal | .necessary => d.necessary
  | .infantsBaptized => d.infantsBaptized
  | _ => False

def isB : Atom → Bool
  | .confersByAct | .signAndSeal | .necessary | .infantsBaptized => true
  | _ => false

def eval (a : Atom) (d : Eucharist.Traditions.Doctrine) : Prop :=
  match a with
  | .breadRemains => d.breadRemains | .bodyAtAltar => d.bodyAtAltar
  | .byMouth => d.receivedByMouth | .unbelievers => d.unbelieversReceiveBody
  | .persists => d.persistsAfterUse | .literal => d.wordsLiteral
  | .givesToFaith => d.givesBodyToFaith | _ => False

def isE : Atom → Bool
  | .breadRemains | .bodyAtAltar | .byMouth | .unbelievers | .persists | .literal
  | .givesToFaith => true
  | _ => false

def pval (a : Atom) (d : Predestination.Traditions.Doctrine) : Prop :=
  match a with
  | .unconditional => d.unconditionalElection | .foreseenFaith => d.foreseenFaithElection
  | _ => False

def isP : Atom → Bool
  | .unconditional | .foreseenFaith => true
  | _ => false

/-! What binds beyond scripture: Trent session 4, Dositheus 2, Epitome (rule and norm),
Westminster I.6 and I.10, Methodist Article V, Second London Confession 1.1 and 1.10. -/

structure Rule where
  /-- Nothing beyond what scripture says or implies binds faith. -/
  scriptureSuffices : Prop

def ruleBundle : Tradition → Rule → Prop
  | cath, d | orth, d => ¬ d.scriptureSuffices
  | luth, d | ref, d | wes, d | bapt, d => d.scriptureSuffices
  | mem, _ => True

def sval (a : Atom) (d : Rule) : Prop :=
  match a with
  | .scriptureSuffices => d.scriptureSuffices
  | _ => False

def isS : Atom → Bool
  | .scriptureSuffices => true
  | _ => false

/-- A bundle agrees with the table on a doctrine's atoms. -/
def Agrees (t : Tradition) (isD : Atom → Bool) (val : Atom → Prop) : Prop :=
  ∀ a, isD a = true → ∀ b, sign t a = some b → (val a ↔ b = true)

theorem J_cath (d) (h : Justification.Traditions.Catholic d) : Agrees cath isJ (jval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases a <;> simp_all [isJ, sign, Atom.row, jval, List.find?]
theorem J_luth (d) (h : Justification.Traditions.Lutheran d) : Agrees luth isJ (jval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases a <;> simp_all [isJ, sign, Atom.row, jval, List.find?]
theorem J_ref (d) (h : Justification.Traditions.Reformed d) : Agrees ref isJ (jval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases a <;> simp_all [isJ, sign, Atom.row, jval, List.find?]
theorem J_orth (d) (h : Justification.Traditions.Orthodox d) : Agrees orth isJ (jval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4⟩ := h
  cases a <;> simp_all [isJ, sign, Atom.row, jval, List.find?]
theorem J_wes (d) (h : Justification.Traditions.Wesleyan d) : Agrees wes isJ (jval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases a <;> simp_all [isJ, sign, Atom.row, jval, List.find?]

theorem B_cath (d) (h : Baptism.Traditions.Catholic d) : Agrees cath isB (bval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases a <;> simp_all [isB, sign, Atom.row, bval, List.find?]
theorem B_luth (d) (h : Baptism.Traditions.Lutheran d) : Agrees luth isB (bval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3⟩ := h
  cases a <;> simp_all [isB, sign, Atom.row, bval, List.find?]
theorem B_ref (d) (h : Baptism.Traditions.Reformed d) : Agrees ref isB (bval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases a <;> simp_all [isB, sign, Atom.row, bval, List.find?]
theorem B_orth (d) (h : Baptism.Traditions.Orthodox d) : Agrees orth isB (bval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases a <;> simp_all [isB, sign, Atom.row, bval, List.find?]

theorem E_cath (d) (h : Eucharist.Traditions.Catholic d) : Agrees cath isE (eval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases a <;> simp_all [isE, sign, Atom.row, eval, List.find?]
theorem E_orth (d) (h : Eucharist.Traditions.Orthodox d) : Agrees orth isE (eval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases a <;> simp_all [isE, sign, Atom.row, eval, List.find?]
theorem E_luth (d) (h : Eucharist.Traditions.Lutheran d) : Agrees luth isE (eval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases a <;> simp_all [isE, sign, Atom.row, eval, List.find?]
theorem E_ref (d) (h : Eucharist.Traditions.Reformed d) : Agrees ref isE (eval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases a <;> simp_all [isE, sign, Atom.row, eval, List.find?]
theorem E_wes (d) (h : Eucharist.Traditions.Wesleyan d) : Agrees wes isE (eval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases a <;> simp_all [isE, sign, Atom.row, eval, List.find?]
theorem J_bapt (d) (h : Justification.Traditions.Baptist d) : Agrees bapt isJ (jval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases a <;> simp_all [isJ, sign, Atom.row, jval, List.find?]
theorem P_bapt (d) (h : Predestination.Traditions.Baptist d) : Agrees bapt isP (pval · d) := by
  intro a ha b hb; obtain ⟨h1, h2⟩ := h
  cases a <;> simp_all [isP, sign, Atom.row, pval, List.find?]
theorem E_bapt (d) (h : Eucharist.Traditions.Baptist d) : Agrees bapt isE (eval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases a <;> simp_all [isE, sign, Atom.row, eval, List.find?]
theorem B_bapt (d) (h : Baptism.Traditions.Baptist d) : Agrees bapt isB (bval · d) := by
  intro a ha b hb; unfold Baptism.Traditions.Baptist at h
  cases a <;> simp_all [isB, sign, Atom.row, bval, List.find?]
theorem B_wes (d) (h : Baptism.Traditions.Wesleyan d) : Agrees wes isB (bval · d) := by
  intro a ha b hb; unfold Baptism.Traditions.Wesleyan at h
  cases a <;> simp_all [isB, sign, Atom.row, bval, List.find?]
theorem E_mem (d) (h : Eucharist.Traditions.Memorialist d) : Agrees mem isE (eval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases a <;> simp_all [isE, sign, Atom.row, eval, List.find?]

theorem P_luth (d) (h : Predestination.Traditions.Lutheran d) : Agrees luth isP (pval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases a <;> simp_all [isP, sign, Atom.row, pval, List.find?]
theorem P_ref (d) (h : Predestination.Traditions.Reformed d) : Agrees ref isP (pval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases a <;> simp_all [isP, sign, Atom.row, pval, List.find?]
theorem P_orth (d) (h : Predestination.Traditions.Orthodox d) : Agrees orth isP (pval · d) := by
  intro a ha b hb; obtain ⟨h1, h2, h3, h4⟩ := h
  cases a <;> simp_all [isP, sign, Atom.row, pval, List.find?]

theorem S_all (t : Tradition) (d) (h : ruleBundle t d) : Agrees t isS (sval · d) := by
  intro a ha b hb
  cases a <;> cases t <;> simp_all [isS, sign, Atom.row, sval, ruleBundle, List.find?]

end Fragmentation
