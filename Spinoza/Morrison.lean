import Spinoza.Ledger

/-! J. Morrison, "The Relation Between Conception and Causation in Spinoza's
Metaphysics", Philosophers' Imprint 13:3 (2013), reconstructs I, P25 without
the converse of A4 (steps d1 to d9). -/

namespace Spinoza

variable (W : World)

/-- d3: if anything inside God causes x, then God causes x. -/
def InternalCausesAreGods (g : W.Thing) : Prop :=
  ∀ y x, W.isIn y g → W.causes y x → W.causes g x

/-- d8, with "without God" read as "outside God": whatever something is
conceived through is inside God. -/
def NothingConceivedOutside (g : W.Thing) : Prop :=
  ∀ x y, W.conceivedThrough x y → W.isIn y g

variable {W : World}

/-- Morrison's argument is valid: no converse of A4 is used. -/
theorem p25_morrison {g : W.Thing} (psr : SufficientReason W) (a4 : CausalAxiom W)
    (d3 : InternalCausesAreGods W g) (d8 : NothingConceivedOutside W g) :
    ∀ x, W.causes g x := by
  intro x
  obtain ⟨y, hy⟩ := psr x
  exact d3 y x (d8 x y (a4 y x hy)) hy

/-- But once P15 puts everything in God and everything has a cause, d3 says as
much as the conclusion. -/
theorem d3_iff_god_causes_all {g : W.Thing} (psr : SufficientReason W)
    (p15 : ∀ y, W.isIn y g) :
    InternalCausesAreGods W g ↔ ∀ x, W.causes g x := by
  constructor
  · intro d3 x
    obtain ⟨y, hy⟩ := psr x
    exact d3 y x (p15 y) hy
  · intro h _ x _ _
    exact h x

/-- The world `chain` satisfies d8 and fails d3, so d3 is what carries the
argument there. -/
theorem chain_d8_not_d3 :
    NothingConceivedOutside chain none ∧ ¬ InternalCausesAreGods chain none := by
  exact ⟨fun _ _ _ => rfl,
    fun d3 => p25_needs_converse.2 (d3 (some 1) (some 0) rfl rfl)⟩

end Spinoza
