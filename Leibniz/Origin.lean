import Leibniz.Basic

/-! # "On the ultimate origination of things" (1697)

Leibniz, *De rerum originatione radicali*, in Jonathan Bennett's translation,
"The Ultimate Origin of Things" (earlymoderntexts.com, read in full). The Latin was not
consulted.

"The one that exists is the one through which the most essence or possibility is brought
into existence ... for perfection is just the amount of essence." "The world is morally most
perfect, because moral perfection is really physical perfection with respect to minds."
"Fit into that as great a variety of kinds of thing as possible." -/

namespace Leibniz

section Amount
variable {W : Type} (reality happiness : W → Nat)

/-- "Moral perfection is really physical perfection with respect to minds": of two worlds,
the one with more reality in its minds has more happiness. -/
def MoralIsReality : Prop := ∀ v w, reality v ≤ reality w ↔ happiness v ≤ happiness w

/-- Most reality need not be most happiness: a world that brings most into existence and
has the least joy. -/
theorem most_reality_needs_moral_identification :
    ∃ (reality happiness : Bool → Nat),
      (∀ v, reality v ≤ reality true) ∧ happiness true < happiness false ∧
      ¬ MoralIsReality reality happiness :=
  ⟨fun w => if w then 2 else 1, fun w => if w then 0 else 1,
    fun v => by cases v <;> decide, by decide,
    fun h => by have := (h false true).1 (by decide); revert this; decide⟩

end Amount

section TwoMeasures
variable {W : Type}

/-- A world beats another if it has at least as much variety and as much order, and more
of one. -/
def Beats (variety order : W → Nat) (w v : W) : Prop :=
  variety v ≤ variety w ∧ order v ≤ order w ∧ (variety v < variety w ∨ order v < order w)

/-- "Greatest variety with greatest order": with two measures there may be no world that
beats every other, and none beats the rest. -/
theorem best_needs_one_measure :
    ∃ (variety order : Bool → Nat), (∀ w, ¬ ∀ v, v ≠ w → Beats variety order w v) ∧
      ∀ w v, ¬ Beats variety order w v :=
  ⟨fun w => if w then 3 else 1, fun w => if w then 1 else 3,
    fun w h => by
      cases w
      · have := h true (by decide); simp [Beats] at this
      · have := h false (by decide); simp [Beats] at this,
    fun w v => by cases w <;> cases v <;> simp [Beats]⟩

end TwoMeasures

end Leibniz
