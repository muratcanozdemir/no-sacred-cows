import Hume.Basic

/-! *Treatise* 1.3.15 (Gutenberg 4705, lines 6395-6464): Hume's rules by which to
judge of causes and effects. Rules 5, 6 and 7, with what each needs.

An instance is a set of features of the object (as a list of yes/no, one place per
feature) and whether the effect followed. -/

namespace Hume.R

/-- An instance: which of three features were present, and the effect. -/
structure Inst where
  f₀ : Bool
  f₁ : Bool
  f₂ : Bool
  effect : Bool

/-- Rule 5: "where several different objects produce the same effect, it must be by
means of some quality which we discover to be common amongst them". The instances
with the effect all share feature 0, say. That is what rule 5 looks for. -/
def CommonTo (xs : List Inst) (f : Inst → Bool) : Prop := ∀ x ∈ xs, x.effect = true → f x = true

/-- The rule rests on "like effects imply like causes" (rule 4's converse). With it,
a common quality is a cause. Without it, two different objects may produce the same
effect by different qualities: plurality of causes. Here instance one has only
feature 0, instance two only feature 1, and both have the effect: no feature is
common to them. -/
theorem rule5_needs_one_cause :
    let xs : List Inst := [⟨true, false, false, true⟩, ⟨false, true, false, true⟩]
    (∀ f : Inst → Bool, (f = Inst.f₀ ∨ f = Inst.f₁ ∨ f = Inst.f₂) → ¬ CommonTo xs f) := by
  intro xs f h
  rcases h with rfl | rfl | rfl <;> simp [CommonTo, xs] <;> decide

/-- Rule 6: "the difference in the effects of two resembling objects must proceed from
that particular, in which they differ". In the data it does: the two instances agree
on features 0 and 1 and differ on feature 2, and so do their effects. -/
def differenceCause : Inst × Inst :=
  (⟨true, true, true, true⟩, ⟨true, true, false, false⟩)

theorem rule6_applies :
    differenceCause.1.f₀ = differenceCause.2.f₀ ∧ differenceCause.1.f₁ = differenceCause.2.f₁ ∧
      differenceCause.1.f₂ ≠ differenceCause.2.f₂ ∧ differenceCause.1.effect ≠ differenceCause.2.effect := by
  decide

/-- It needs that the features listed are all there are. Two instances alike in every
listed feature can still differ in effect, if there is an unlisted one (the grain of
dust). Then the difference "proceeds from" no listed particular. -/
theorem rule6_needs_complete_features :
    ∃ x y : Inst, x.f₀ = y.f₀ ∧ x.f₁ = y.f₁ ∧ x.f₂ = y.f₂ ∧ x.effect ≠ y.effect :=
  ⟨⟨true, true, true, true⟩, ⟨true, true, true, false⟩, rfl, rfl, rfl, by decide⟩

/-- Rule 7: "when any object encreases or diminishes with the encrease or diminution
of its cause, it is to be regarded as a compounded effect". With the warning:
"A certain degree of heat gives pleasure; ... it degenerates into pain". Pleasure at
each degree of heat, rising to 5 and falling after. -/
def pleasure (heat : Nat) : Nat := if heat ≤ 5 then heat else 10 - heat

/-- Over the range tried, more heat is more pleasure at every step. -/
theorem pleasure_rises_in_range : ∀ h, h < 5 → pleasure h < pleasure (h + 1) := by decide

/-- Beyond the range the same rule would predict wrongly: it does not follow that
"if you augment it beyond a certain degree, the pleasure will likewise augment". -/
theorem variation_needs_the_range : pleasure 8 < pleasure 5 := by decide

/-- No finite run of rising steps gives that it keeps rising: for each stretch there
is a world (a turning point beyond it) that agrees with this one on the stretch and
falls after. -/
theorem any_range_can_turn (n : Nat) :
    ∃ f : Nat → Nat, (∀ h, h < n → f h < f (h + 1)) ∧ f (n + 1) < f n :=
  ⟨fun h => if h ≤ n then h + 1 else n + 1 - (h - n), fun h hh => by
    simp only []; split <;> split <;> omega, by
    have h1 : ¬ (n + 1 ≤ n) := by omega
    simp [h1]⟩

end Hume.R
