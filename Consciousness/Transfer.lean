/-! Carrying a theory found to hold in humans to another kind of system. Butlin
and others state the gap (`literature.md`); this names the premise. -/

namespace Consciousness

structure World (E : Type) where
  workspace : E → Prop
  experiences : E → Prop

variable {E : Type}

/-! ### Carrying a theory from humans to another kind of system -/

def HoldsInHumans (w : World E) (human : E → Prop) : Prop :=
  ∀ e, human e → (w.experiences e ↔ w.workspace e)

/-- Whatever else differs, two systems alike in workspace are alike in
experience. This is what a finding on humans does not itself supply. -/
def BackgroundInvariance (w : World E) : Prop :=
  ∀ a b, (w.workspace a ↔ w.workspace b) → (w.experiences a ↔ w.experiences b)

theorem carries_over {w : World E} {human : E → Prop} {h e : E}
    (found : HoldsInHumans w human) (inv : BackgroundInvariance w)
    (hh : human h) (hw : w.workspace h) (ew : w.workspace e) : w.experiences e :=
  (inv h e ⟨fun _ => ew, fun _ => hw⟩).1 ((found h hh).2 hw)

/-- A human (`true`) and a machine (`false`), both with a workspace. -/
def humanOnly : World Bool :=
  ⟨fun _ => True, (· = true)⟩

theorem does_not_carry_unaided :
    HoldsInHumans humanOnly (· = true) ∧ humanOnly.workspace false ∧
      ¬ humanOnly.experiences false :=
  ⟨fun _ h => ⟨fun _ => trivial, fun _ => h⟩, trivial, Bool.false_ne_true⟩

end Consciousness
