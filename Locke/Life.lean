import Locke.Individuation

/-! §4-10 and §31: masses, plants, animals, men, and identity "suited to the
idea". -/

namespace Locke

/-- §4: a mass keeps its atoms. So if what is in the oak's place changes its
atoms, no one mass is there at both times, though one oak is. -/
theorem oak_outlasts_its_masses {Mass Atom : Type} (atoms : Mass → Atom → Prop)
    (massAt : Nat → Mass) {s t : Nat} {a : Atom}
    (had : atoms (massAt s) a) (lost : ¬ atoms (massAt t) a) :
    massAt s ≠ massAt t :=
  fun e => lost (e ▸ had)

/-- Oak and mass are in one place, and are two. Exclusion then needs them to be
of two kinds. -/
theorem coincidents_differ_in_kind {Thing Kind Place : Type}
    (h : History Thing Kind Place) (ex : h.Exclusion) {x y t p}
    (ne : x ≠ y) (hx : h.occ x t p) (hy : h.occ y t p) : h.kind x ≠ h.kind y :=
  fun k => ne (ex x y t p k hx hy)

/-- "Same F" read as: an F, and identical. -/
def SameAs {α : Type} (F : α → Prop) (x y : α) : Prop := F x ∧ x = y

/-- Read so, "same oak but not same mass" is impossible for one pair of things. -/
theorem sortals_cannot_diverge {α : Type} {F G : α → Prop} {x y : α}
    (f : SameAs F x y) (g : G x) : SameAs G x y :=
  ⟨g, f.2⟩

/-- Read as two unrelated equivalences, it is possible. This is what a
relative-identity reading has to take "same F" to be. -/
theorem relative_identity_can_diverge :
    ∃ sameOak sameMass : Bool → Bool → Prop,
      Equivalence sameOak ∧ Equivalence sameMass ∧
      sameOak true false ∧ ¬ sameMass true false :=
  ⟨fun _ _ => True, Eq,
    ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, trivial, by decide⟩

/-- §5: an account of what an organised body is at a time does not fix which
bodies at different times are one plant (Alston and Bennett). Two relations agree
at every instant and disagree across them. -/
theorem snapshot_does_not_fix_persistence :
    ∃ R S : Bool × Nat → Bool × Nat → Prop,
      Equivalence R ∧ Equivalence S ∧
      (∀ x y, x.2 = y.2 → (R x y ↔ S x y)) ∧
      R (true, 0) (true, 1) ∧ ¬ S (true, 0) (true, 1) := by
  refine ⟨fun x y => x.1 = y.1, fun x y => x = y,
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_, rfl, by simp⟩
  intro x y ht
  exact ⟨fun hb => Prod.ext hb ht, fun e => e ▸ rfl⟩

/-- §7: if one soul made one man, and a man is not a hog, no soul could pass
from a man to a hog. So transmigration and the soul criterion give a hog that is
a man. -/
theorem soul_criterion_forbids_transmigration {Body Soul : Type}
    (soul : Body → Soul) (human : Body → Prop) (sameMan : Body → Body → Prop)
    (bySoul : ∀ a b, soul a = soul b → sameMan a b)
    (menAreHuman : ∀ a b, sameMan a b → human a → human b)
    {a b : Body} (ha : human a) (hb : ¬ human b) : soul a ≠ soul b :=
  fun e => hb (menAreHuman a b (bySoul a b e) ha)

/-- §8, §31: one idea, one identity. Substance, man and person can come apart in
any combination, so no one of them settles another without a further premise. -/
theorem three_identities_independent (sub man per : Prop) [Decidable sub]
    [Decidable man] [Decidable per] :
    ∃ soul body self : Bool → Bool,
      (soul true = soul false ↔ sub) ∧ (body true = body false ↔ man) ∧
      (self true = self false ↔ per) := by
  have pick : ∀ (q : Prop) [Decidable q],
      ∃ f : Bool → Bool, (f true = f false ↔ q) := by
    intro q _
    by_cases hq : q
    · exact ⟨fun _ => true, by simp [hq]⟩
    · exact ⟨id, by simp [hq]⟩
  obtain ⟨a, ha⟩ := pick sub
  obtain ⟨b, hb⟩ := pick man
  obtain ⟨c, hc⟩ := pick per
  exact ⟨a, b, c, ha, hb, hc⟩

/-- §9-10: if "man" stands for an animal of a certain shape, reason does not
come into it: a rational parrot is no man and a dull creature of our shape is
one. This is the definition applied, not an argument for it. -/
theorem man_by_shape :
    ∃ shaped rational man : Bool → Prop, (∀ x, man x ↔ shaped x) ∧
      (rational false ∧ ¬ man false) ∧ (¬ rational true ∧ man true) :=
  ⟨fun x => x = true, fun x => x = false, fun x => x = true,
    fun _ => Iff.rfl, ⟨rfl, by simp⟩, ⟨by simp, rfl⟩⟩

end Locke
