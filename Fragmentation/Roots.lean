import Fragmentation.Table

/-! How many independent premises the recorded splits need, and a set that suffices.

A *root* is a yes or no for each tradition. It *expresses* an atom if the atom's sign, in every
tradition where the texts settle it, is the root's value or its negation (one flip for the whole
atom). Two atoms that no single root can express are *incompatible*. A set of roots *covers* the
atoms if each atom is expressed by one of them.

What is proved here is arithmetic on the table: (1) any cover has at least seven roots, because
seven atoms are pairwise incompatible; (2) seven roots cover every atom. Both are about covers in
which each atom is one root; (3) if an atom may combine roots, three suffice and two do not. Identifying a root with a
doctrinal principle is a premise, stated in `Premises.lean`; so is the reading of the texts that
made the table. -/

namespace Fragmentation
open Tradition

/-- A root `r` expresses `a` with flip `f`. -/
def Expresses (r : Tradition → Bool) (f : Bool) (a : Atom) : Prop :=
  ∀ t b, sign t a = some b → b = xor (r t) f

/-- A single root can express both atoms, one with some flip and the other with some flip. -/
def Compat (a b : Atom) : Bool :=
  [false, true].any fun f => allT.all fun t =>
    match sign t a, sign t b with
    | some x, some y => x == xor y f
    | _, _ => true

theorem compat_of_expresses {r : Tradition → Bool} {f g : Bool} {a b : Atom}
    (ha : Expresses r f a) (hb : Expresses r g b) : Compat a b = true := by
  have key : ∀ t, ∀ x y, sign t a = some x → sign t b = some y → x = xor y (xor f g) := by
    intro t x y hx hy
    have h1 := ha t x hx
    have h2 := hb t y hy
    subst h1; subst h2
    cases r t <;> cases f <;> cases g <;> rfl
  simp only [Compat, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
  have : ∀ h : Bool, h = xor f g →
      (allT.all fun t => match sign t a, sign t b with
        | some x, some y => x == xor y h
        | _, _ => true) = true := by
    intro h hh
    simp only [List.all_eq_true]
    intro t _
    split
    · rename_i x y hx hy; simp [key t x y hx hy, hh]
    · rfl
  cases hfg : xor f g
  · exact Or.inl (this false hfg.symm)
  · exact Or.inr (this true hfg.symm)

/-- Seven atoms no two of which one root can express: faith alone, the will in conversion, loss
of grace, the body on the altar, whether the supper gives the body to faith, the Latin account of
the persons, and infant baptism. -/
def clique : List Atom :=
  [.faithAlone, .willPassive, .canFall, .bodyAtAltar, .givesToFaith, .relationsOnly,
   .infantsBaptized]

theorem clique_incompatible : clique.Pairwise (fun a b => Compat a b = false) := by
  decide

/-- Distinct numbers below `n` are at most `n` in number. -/
theorem length_le_of_nodup_lt : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) →
    l.length ≤ n
  | 0, l, _, h => by
    cases l with
    | nil => simp
    | cons x xs => exact absurd (h x (List.mem_cons_self ..)) (Nat.not_lt_zero x)
  | n + 1, l, hl, h => by
    have ih := length_le_of_nodup_lt n (l.erase n) (hl.erase n) (fun x hx => by
      have hm := hl.mem_erase_iff.mp hx
      have := h x hm.2
      have := hm.1
      omega)
    rw [List.length_erase] at ih
    split at ih <;> omega

/-- Any family of roots that expresses every atom has at least seven members. -/
theorem at_least_seven (n : Nat) (roots : Fin n → Tradition → Bool)
    (hcover : ∀ a, ∃ i f, Expresses (roots i) f a) : 7 ≤ n := by
  let pick : Atom → Fin n := fun a => Classical.choose (hcover a)
  have spec : ∀ a, ∃ f, Expresses (roots (pick a)) f a := fun a => Classical.choose_spec (hcover a)
  have nodup : (clique.map fun a => (pick a).val).Nodup := by
    refine List.pairwise_map.mpr (clique_incompatible.imp ?_)
    intro a b hab h
    obtain ⟨f, ha⟩ := spec a
    obtain ⟨g, hb⟩ := spec b
    rw [Fin.ext h] at ha
    have := compat_of_expresses ha hb
    simp_all
  have := length_le_of_nodup_lt n _ nodup (fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact (pick a).isLt)
  simpa [clique] using this

/-! ### Seven roots that suffice -/

/-- The seven roots, by the tradition they hold in. -/
def root : Fin 7 → Tradition → Bool
  | 0 => fun t => match t with   -- righteousness reckoned, not made
    | cath => false | orth => false | _ => true
  | 1 => fun t => match t with   -- conversion is God's alone
    | luth => true | ref => true | bapt => true | _ => false
  | 2 => fun t => match t with   -- grace is not lost, and is not tied to the means
    | ref => true | bapt => true | _ => false
  | 3 => fun t => match t with   -- signs give what they signify, to faith at least
    | mem => false | _ => true
  | 4 => fun t => match t with   -- how causes are counted among the persons
    | cath => true | _ => false
  | 5 => fun t => match t with   -- the body is given spiritually only, not at the altar
    | ref => true | wes => true | mem => true | bapt => true | _ => false
  | 6 => fun t => match t with   -- infants are baptized, without a profession of their own
    | bapt => false | _ => true

/-- The root that expresses each atom, and with which flip. -/
def cover : Atom → Fin 7 × Bool
  | .forensic | .faithAlone | .certain | .breadRemains | .scriptureSuffices => (0, false)
  | .meritAfter | .persists => (0, true)
  | .willPassive | .unconditional => (1, false)
  | .foreseenFaith => (1, true)
  | .signAndSeal => (2, false)
  | .canFall | .essence | .confersByAct | .necessary => (2, true)
  | .givesToFaith => (3, false)
  | .relationsOnly => (4, false)
  | .oneCause => (4, true)
  | .bodyAtAltar | .byMouth | .unbelievers | .literal => (5, true)
  | .infantsBaptized => (6, false)

theorem seven_suffice : ∀ a, Expresses (root (cover a).1) (cover a).2 a := by
  intro a t b h
  revert h
  cases a <;> cases t <;> simp [cover, root, sign, Atom.row, List.find?]

/-- Exactly seven: no fewer roots can express the table, and seven do. -/
theorem exactly_seven :
    (∀ n (roots : Fin n → Tradition → Bool), (∀ a, ∃ i f, Expresses (roots i) f a) → 7 ≤ n) ∧
    (∀ a, ∃ i f, Expresses (root i) f a) :=
  ⟨at_least_seven, fun a => ⟨(cover a).1, (cover a).2, seven_suffice a⟩⟩

/-! ### If an atom may turn on several roots at once

The count of seven holds when each atom is one root or its negation. If an atom may be any
combination of the roots (and, or, not), the number is three: seven positions that all differ need
three yes/no answers to tell apart, and three are enough for any atom. -/

/-- The roots express `a` in combination: its sign is some function of their answers. -/
def Combined {n : Nat} (roots : Fin n → Tradition → Bool) (a : Atom) : Prop :=
  ∃ g : (Fin n → Bool) → Bool, ∀ t b, sign t a = some b → b = g (fun i => roots i t)

/-- Some atom parts the two traditions. -/
def Parted (s t : Tradition) : Bool :=
  allA.any fun a => match sign s a, sign t a with
    | some x, some y => x != y
    | _, _ => false

/-- Every two of the seven positions are parted by some atom. -/
theorem all_parted : allT.all (fun s => allT.all fun t => s == t || Parted s t) = true := by
  decide

/-- A number for each tradition, read back by the three roots `bits`. -/
def code : Tradition → Nat
  | .cath => 0 | .luth => 1 | .ref => 2 | .orth => 3 | .wes => 4 | .mem => 5 | .bapt => 6

def bits (i : Fin 3) (t : Tradition) : Bool := (code t).testBit i.val

/-- Three roots express every atom in combination. -/
theorem three_suffice_combined : ∀ a, Combined bits a := by
  intro a
  refine ⟨fun v => allT.any fun t => bits 0 t == v 0 && bits 1 t == v 1 && bits 2 t == v 2 && sign t a == some true, ?_⟩
  intro t b h
  revert h
  revert b
  cases a <;> cases t <;> decide

/-- Two roots give only four profiles, so they cannot. -/
theorem two_do_not (roots : Fin 2 → Tradition → Bool) : ¬ ∀ a, Combined roots a := by
  intro h
  have same : ∀ s t, (∀ i, roots i s = roots i t) → Parted s t = false := by
    intro s t e
    simp only [Parted, List.any_eq_false]
    intro a _
    obtain ⟨g, hg⟩ := h a
    have ev : (fun i => roots i s) = (fun i => roots i t) := funext e
    split
    · rename_i x y hx hy
      have := hg s x hx
      have := hg t y hy
      simp_all
    · simp
  let p : Tradition → Nat := fun t => (roots 0 t).toNat * 2 + (roots 1 t).toNat
  have inj : ∀ s t, p s = p t → s = t := by
    intro s t e
    have e2 : ∀ i, roots i s = roots i t := by
      have h01 : roots 0 s = roots 0 t ∧ roots 1 s = roots 1 t := by
        revert e
        simp only [p]
        cases roots 0 s <;> cases roots 1 s <;> cases roots 0 t <;> cases roots 1 t <;> decide
      intro i
      match i with
      | 0 => exact h01.1
      | 1 => exact h01.2
    have hp := same s t e2
    revert hp
    cases s <;> cases t <;> decide
  have nodup : (allT.map p).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp (S := fun a b => p a ≠ p b) ?_
      (show allT.Nodup by decide))
    intro a b hab e
    exact hab (inj a b e)
  have := length_le_of_nodup_lt 4 _ nodup (fun x hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    simp only [p]
    cases roots 0 t <;> cases roots 1 t <;> decide)
  simp [allT] at this

/-! ### Which positions include which -/

/-- What was read for a tradition on a root, through any atom. -/
def cell (t : Tradition) (i : Fin 7) : Option Bool :=
  match allA.find? (fun a => (cover a).1 == i && (sign t a).isSome) with
  | some a => (sign t a).map (xor · (cover a).2)
  | none => none

/-- On the four roots that divide the western traditions (reckoned, God alone, grace not lost,
spiritual presence only), every cell is read from a document. -/
theorem cells_read :
    [cath, orth, wes, luth, ref].map (fun t => [0, 1, 2, 5].map (cell t)) =
      [[some false, some false, some false, some false],
       [some false, some false, some false, some false],
       [some true, some false, some false, some true],
       [some true, some true, some false, some false],
       [some true, some true, some true, some true]] := by
  decide

/-- The positions of `t` on those roots include all those of `s`. -/
def Below (s t : Tradition) : Bool :=
  ([0, 1, 2, 5] : List (Fin 7)).all fun i => cell s i != some true || cell t i == some true

/-- The Reformed hold all that the others hold, and all hold what the Catholic and Orthodox hold,
but the Wesleyan and the Lutheran are not comparable: no single ladder. -/
theorem not_a_ladder :
    Below wes ref = true ∧ Below luth ref = true ∧ Below cath wes = true ∧
    Below cath luth = true ∧ Below wes luth = false ∧ Below luth wes = false := by
  decide

/-- The Baptist answers every one of the first four western roots as the Reformed do. What parts
them in the table is infant baptism. -/
theorem baptist_reformed :
    ([0, 1, 2, 3, 5] : List (Fin 7)).all (fun i => cell bapt i == cell ref i) = true ∧
    cell ref 6 = some true ∧ cell bapt 6 = some false := by
  decide

end Fragmentation
