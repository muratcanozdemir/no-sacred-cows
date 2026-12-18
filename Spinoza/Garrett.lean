import Spinoza.Necessity

/-! D. Garrett, "Spinoza's Necessitarianism", reply to the contingency of the
whole series of finite modes: only the series expressing the greatest reality
and perfection is possible (pp. 103-105 of the 2018 reprint). -/

namespace Spinoza

variable {F : Frame}

/-- If every world realises a maximal series and only one series is maximal,
P33 follows. -/
theorem p33_garrett (maximal : (F.Mode → Prop) → Prop)
    (realised : ∀ w, maximal (F.existsIn w))
    (unique : ∀ S T, maximal S → maximal T → ∀ m, S m ↔ T m) : Necessitarian F :=
  fun w v m => unique _ _ (realised w) (realised v) m

/-- Uniqueness carries it: with ties the two worlds of `series` remain. -/
theorem maximality_needs_uniqueness :
    ∃ maximal : (series.Mode → Prop) → Prop,
      (∀ w, maximal (series.existsIn w)) ∧ ¬ Necessitarian series :=
  ⟨fun _ => True, fun _ => trivial, series_contingent⟩

end Spinoza
