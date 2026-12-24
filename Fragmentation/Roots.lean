import Fragmentation.Table

/-! How many independent premises the recorded splits need, and a set that suffices.

A *root* is a yes or no for each tradition. It *expresses* an atom if the atom's sign, in every
tradition where the texts settle it, is the root's value or its negation (one flip for the whole
atom). Two atoms that no single root can express are *incompatible*. A set of roots *covers* the
atoms if each atom is expressed by one of them.

What is proved here is arithmetic on the table: (1) any cover has at least six roots, because
six atoms are pairwise incompatible; (2) six roots cover every atom. Identifying a root with a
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

/-- Six atoms no two of which one root can express: faith alone, the will in conversion, loss of
grace, the body on the altar, whether the supper gives the body to faith, and the Latin account
of the persons. -/
def clique : List Atom :=
  [.faithAlone, .willPassive, .canFall, .bodyAtAltar, .givesToFaith, .relationsOnly]

theorem clique_incompatible :
    clique.Pairwise (fun a b => Compat a b = false) := by
  decide

/-- Any family of roots that expresses every atom has at least six members. -/
theorem at_least_six (n : Nat) (roots : Fin n → Tradition → Bool)
    (hcover : ∀ a, ∃ i f, Expresses (roots i) f a) : 6 ≤ n := by
  apply Nat.ge_of_not_lt
  intro hn
  have pick : ∀ a, ∃ i : Fin n, ∃ f, Expresses (roots i) f a := hcover
  obtain ⟨i1, f1, h1⟩ := pick .faithAlone
  obtain ⟨i2, f2, h2⟩ := pick .willPassive
  obtain ⟨i3, f3, h3⟩ := pick .canFall
  obtain ⟨i4, f4, h4⟩ := pick .bodyAtAltar
  obtain ⟨i5, f5, h5⟩ := pick .givesToFaith
  obtain ⟨i6, f6, h6⟩ := pick .relationsOnly
  have c := clique_incompatible
  simp only [clique, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff,
    implies_true] at c
  obtain ⟨⟨c12, c13, c14, c15, c16⟩, ⟨c23, c24, c25, c26⟩, ⟨c34, c35, c36⟩, ⟨c45, c46⟩, c56⟩ := c
  have d : ∀ {i j : Fin n} {f g a b}, Expresses (roots i) f a → Expresses (roots j) g b →
      Compat a b = false → i ≠ j := by
    intro i j f g a b ha hb hab hij
    subst hij
    have := compat_of_expresses ha hb
    simp_all
  have e12 := d h1 h2 c12; have e13 := d h1 h3 c13; have e14 := d h1 h4 c14
  have e15 := d h1 h5 c15; have e16 := d h1 h6 c16; have e23 := d h2 h3 c23
  have e24 := d h2 h4 c24; have e25 := d h2 h5 c25; have e26 := d h2 h6 c26
  have e34 := d h3 h4 c34; have e35 := d h3 h5 c35; have e36 := d h3 h6 c36
  have e45 := d h4 h5 c45; have e46 := d h4 h6 c46; have e56 := d h5 h6 c56
  have := i1.isLt; have := i2.isLt; have := i3.isLt; have := i4.isLt; have := i5.isLt
  have := i6.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

/-! ### Six roots that suffice -/

/-- The six roots, by the tradition they hold in. -/
def root : Fin 6 → Tradition → Bool
  | 0 => fun t => match t with   -- righteousness reckoned, not made
    | cath => false | orth => false | _ => true
  | 1 => fun t => match t with   -- conversion is God's alone
    | luth => true | ref => true | _ => false
  | 2 => fun t => match t with   -- grace is not lost, and is not tied to the means
    | ref => true | _ => false
  | 3 => fun t => match t with   -- signs give what they signify, to faith at least
    | mem => false | _ => true
  | 4 => fun t => match t with   -- how causes are counted among the persons
    | cath => true | _ => false
  | 5 => fun t => match t with   -- the body is given spiritually only, not at the altar
    | ref => true | wes => true | mem => true | _ => false

/-- The root that expresses each atom, and with which flip. -/
def cover : Atom → Fin 6 × Bool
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

theorem six_suffice : ∀ a, Expresses (root (cover a).1) (cover a).2 a := by
  intro a t b h
  revert h
  cases a <;> cases t <;> simp [cover, root, sign, Atom.row, List.find?]

/-- Exactly six: no fewer roots can express the table, and six do. -/
theorem exactly_six :
    (∀ n (roots : Fin n → Tradition → Bool), (∀ a, ∃ i f, Expresses (roots i) f a) → 6 ≤ n) ∧
    (∀ a, ∃ i f, Expresses (root i) f a) :=
  ⟨at_least_six, fun a => ⟨(cover a).1, (cover a).2, six_suffice a⟩⟩

/-! ### Which positions include which -/

/-- What was read for a tradition on a root, through any atom. -/
def cell (t : Tradition) (i : Fin 6) : Option Bool :=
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
  ([0, 1, 2, 5] : List (Fin 6)).all fun i => cell s i != some true || cell t i == some true

/-- The Reformed hold all that the others hold, and all hold what the Catholic and Orthodox hold,
but the Wesleyan and the Lutheran are not comparable: no single ladder. -/
theorem not_a_ladder :
    Below wes ref = true ∧ Below luth ref = true ∧ Below cath wes = true ∧
    Below cath luth = true ∧ Below wes luth = false ∧ Below luth wes = false := by
  decide

end Fragmentation
