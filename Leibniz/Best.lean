import Leibniz.Basic

/-! §53 to §55: God chooses a world only if there is a reason to choose it
rather than any other. -/

namespace Leibniz

def Reason {W : Type} (better : W → W → Prop) (w : W) : Prop :=
  ∀ v, v ≠ w → better w v

/-- At most one world can have such a reason. -/
theorem reason_unique {W : Type} {better : W → W → Prop}
    (asym : ∀ a b, better a b → ¬ better b a) {u w : W}
    (hu : Reason better u) (hw : Reason better w) : u = w :=
  Classical.byContradiction fun h =>
    asym _ _ (hu w (Ne.symm h)) (hw u h)

/-- If above every world there is a better, none has it. -/
theorem no_maximum_no_reason {W : Type} {better : W → W → Prop}
    (asym : ∀ a b, better a b → ¬ better b a)
    (irrefl : ∀ a, ¬ better a a)
    (up : ∀ w, ∃ v, better v w) (w : W) : ¬ Reason better w := by
  intro h
  obtain ⟨v, hv⟩ := up w
  by_cases e : v = w
  · exact irrefl w (e ▸ hv)
  · exact asym _ _ hv (h v e)

/-- A tie at the top is as bad as no top: if nothing beats `a`, and `a` does not
beat some other world `b`, no world has a reason. -/
theorem tie_no_reason {W : Type} {better : W → W → Prop} {a b : W} (ne : a ≠ b)
    (ab : ¬ better a b)
    (top : ∀ v, ¬ better v a) (w : W) : ¬ Reason better w := by
  intro h
  by_cases e : a = w
  · subst e
    exact ab (h b (Ne.symm ne))
  · exact top w (h a e)

end Leibniz
