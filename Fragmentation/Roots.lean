import Fragmentation.Table

/-! How many independent premises the recorded splits need, and a set that suffices.

A *root* is a yes or no for each tradition. It *expresses* an atom if the atom's sign, in every
tradition where the texts settle it, is the root's value or its negation (one flip for the whole
atom). Two atoms that no single root can express are *incompatible*. A set of roots *covers* the
atoms if each atom is expressed by one of them.

What is proved here is arithmetic on the table: (1) any cover has at least five roots, because
five atoms are pairwise incompatible; (2) five roots cover every atom. Identifying a root with a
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

/-- Five atoms no two of which one root can express: the Reformation's faith alone, the will in
conversion, loss of grace, whether the supper gives the body to faith, and the Latin account of
the persons. -/
def clique : List Atom := [.faithAlone, .willPassive, .canFall, .givesToFaith, .relationsOnly]

theorem clique_incompatible :
    Compat .faithAlone .willPassive = false ∧ Compat .faithAlone .canFall = false ∧
    Compat .faithAlone .givesToFaith = false ∧ Compat .faithAlone .relationsOnly = false ∧
    Compat .willPassive .canFall = false ∧ Compat .willPassive .givesToFaith = false ∧
    Compat .willPassive .relationsOnly = false ∧ Compat .canFall .givesToFaith = false ∧
    Compat .canFall .relationsOnly = false ∧ Compat .givesToFaith .relationsOnly = false := by
  decide

/-- Any family of roots that expresses every atom has at least five members. -/
theorem at_least_five (n : Nat) (roots : Fin n → Tradition → Bool)
    (hcover : ∀ a, ∃ i f, Expresses (roots i) f a) : 5 ≤ n := by
  apply Nat.ge_of_not_lt
  intro hn
  have pick : ∀ a, ∃ i : Fin n, ∃ f, Expresses (roots i) f a := hcover
  obtain ⟨i1, f1, h1⟩ := pick .faithAlone
  obtain ⟨i2, f2, h2⟩ := pick .willPassive
  obtain ⟨i3, f3, h3⟩ := pick .canFall
  obtain ⟨i4, f4, h4⟩ := pick .givesToFaith
  obtain ⟨i5, f5, h5⟩ := pick .relationsOnly
  obtain ⟨c12, c13, c14, c15, c23, c24, c25, c34, c35, c45⟩ := clique_incompatible
  have d : ∀ {i j : Fin n} {f g a b}, Expresses (roots i) f a → Expresses (roots j) g b →
      Compat a b = false → i ≠ j := by
    intro i j f g a b ha hb hab hij
    subst hij
    have := compat_of_expresses ha hb
    simp_all
  have e12 := d h1 h2 c12; have e13 := d h1 h3 c13; have e14 := d h1 h4 c14
  have e15 := d h1 h5 c15; have e23 := d h2 h3 c23; have e24 := d h2 h4 c24
  have e25 := d h2 h5 c25; have e34 := d h3 h4 c34; have e35 := d h3 h5 c35
  have e45 := d h4 h5 c45
  have := i1.isLt; have := i2.isLt; have := i3.isLt; have := i4.isLt; have := i5.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

/-! ### Five roots that suffice -/

/-- The five roots, by the tradition they hold in. -/
def root : Fin 5 → Tradition → Bool
  | 0 => fun t => match t with   -- righteousness reckoned, not made
    | cath => false | orth => false | luth => true | ref => true | wes => true | mem => false
  | 1 => fun t => match t with   -- conversion is God's alone
    | cath => false | orth => false | wes => false | luth => true | ref => true | mem => true
  | 2 => fun t => match t with   -- the gift follows the decree, not the outward means
    | cath => false | orth => false | wes => false | luth => false | ref => true | mem => true
  | 3 => fun t => match t with   -- signs give what they signify, to faith at least
    | mem => false | _ => true
  | 4 => fun t => match t with   -- how causes are counted among the persons
    | cath => true | orth => false | _ => false

/-- The root that expresses each atom, and with which flip. -/
def cover : Atom → Fin 5 × Bool
  | .forensic | .faithAlone | .certain => (0, false)
  | .meritAfter => (0, true)
  | .willPassive | .unconditional | .breadRemains => (1, false)
  | .foreseenFaith | .persists => (1, true)
  | .signAndSeal => (2, false)
  | .canFall | .essence | .confersByAct | .necessary | .bodyAtAltar | .byMouth
  | .unbelievers | .literal => (2, true)
  | .givesToFaith => (3, false)
  | .relationsOnly => (4, false)
  | .oneCause => (4, true)

theorem five_suffice : ∀ a, Expresses (root (cover a).1) (cover a).2 a := by
  intro a t b h
  revert h
  cases a <;> cases t <;> simp [cover, root, sign, Atom.row, List.find?]

/-- Exactly five: no fewer roots can express the table, and five do. -/
theorem exactly_five :
    (∀ n (roots : Fin n → Tradition → Bool), (∀ a, ∃ i f, Expresses (roots i) f a) → 5 ≤ n) ∧
    (∀ a, ∃ i f, Expresses (root i) f a) :=
  ⟨at_least_five, fun a => ⟨(cover a).1, (cover a).2, five_suffice a⟩⟩

/-! ### Every cell the chain depends on is read from a text, not chosen -/

/-- The first three roots, for the five traditions that have positions on them. -/
def cell (t : Tradition) (i : Fin 5) : Option Bool :=
  match allA.find? (fun a => (cover a).1 == i && (sign t a).isSome) with
  | some a => (sign t a).map (xor · (cover a).2)
  | none => none

theorem cells_read :
    cell cath 0 = some false ∧ cell cath 1 = some false ∧ cell cath 2 = some false ∧
    cell orth 0 = some false ∧ cell orth 1 = some false ∧ cell orth 2 = some false ∧
    cell wes 0 = some true ∧ cell wes 1 = some false ∧ cell wes 2 = some false ∧
    cell luth 0 = some true ∧ cell luth 1 = some true ∧ cell luth 2 = some false ∧
    cell ref 0 = some true ∧ cell ref 1 = some true ∧ cell ref 2 = some true := by
  decide

/-- Reading the first three roots as membership, each tradition holds all those of the one
before it: Catholic and Orthodox hold none, the Wesleyan the first, the Lutheran the first two,
the Reformed all three. -/
theorem chain :
    (∀ i : Fin 3, cell cath i.castSucc.castSucc = cell orth i.castSucc.castSucc) ∧
    (∀ i : Fin 3, (cell cath i.castSucc.castSucc = some true → cell wes i.castSucc.castSucc = some true)) ∧
    (∀ i : Fin 3, (cell wes i.castSucc.castSucc = some true → cell luth i.castSucc.castSucc = some true)) ∧
    (∀ i : Fin 3, (cell luth i.castSucc.castSucc = some true → cell ref i.castSucc.castSucc = some true)) := by
  decide

end Fragmentation
