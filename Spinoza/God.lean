import Spinoza.Propositions

namespace Spinoza

/-! ### A repair that leaves room for God, and what it costs -/

variable (W : World)

/-- Substances sharing one attribute share them all. -/
def ShareOneShareAll : Prop :=
  ∀ s t a, Substance W s → Substance W t → W.has s a → W.has t a →
    ∀ b, W.has s b ↔ W.has t b

variable {W : World}

/-- Given discernibility, the repair is equivalent to P5 itself. -/
theorem shareAll_iff_p5 (hd : AttrDiscernible W) :
    ShareOneShareAll W ↔ NoSharedAttribute W := by
  constructor
  · intro h s t a hs ht hsa hta
    exact hd s t hs ht (h s t a hs ht hsa hta)
  · intro h s t a hs ht hsa hta b
    rw [h s t a hs ht hsa hta]

/-- P14: if a substance has every attribute, and every substance has some
attribute, then P5 leaves no other substance. -/
theorem p14 (h5 : NoSharedAttribute W) {g : W.Thing} (hg : Substance W g)
    (all : ∀ a, W.has g a) (some : ∀ s, Substance W s → ∃ a, W.has s a) :
    ∀ s, Substance W s → s = g := by
  intro s hs
  obtain ⟨a, ha⟩ := some s hs
  exact h5 s g a hs hg ha (all a)

/-! ### One substance with infinitely many attributes -/

def monism : World where
  Thing := Unit
  Attr := Nat
  isIn := Eq
  conceivedThrough := Eq
  causes := fun _ _ => False
  has := fun _ _ => True

theorem monism_god : Substance monism () ∧ ∀ a, monism.has () a :=
  ⟨⟨rfl, rfl, fun _ h => h.symm, fun _ h => h.symm⟩, fun _ => trivial⟩

theorem monism_discernible : AttrDiscernible monism := by
  intro s t _ _ _
  cases s; cases t; rfl

theorem monism_shareAll : ShareOneShareAll monism := by
  intro _ _ _ _ _ _ _ _
  exact Iff.rfl

end Spinoza
