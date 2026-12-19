import Leibniz.Best

/-! Longer forms of arguments, with each step the text gives. -/

namespace Leibniz

/-- §46 with §33: the opposite of a necessary truth is impossible, and every
choice God could make is possible. -/
theorem necessary_under_any_choice {C T : Type} (holds : C → T → Prop) (necessary : T → Prop)
    (possible : C → Prop) (all : ∀ c, possible c)
    (opposite : ∀ t, necessary t → ∀ c, possible c → holds c t) {t : T} (h : necessary t) :
    ∀ c d, holds c t ∧ holds d t :=
  fun c d => ⟨opposite t h c (all c), opposite t h d (all d)⟩

/-- §32, §53: every fact has a sufficient reason, the choice of this world is a
fact, and at most one world has a reason of the kind that decides. -/
theorem choice_has_reason {W : Type} {better : W → W → Prop} (chosen : W)
    (psr : ∀ w, w = chosen → Reason better w) (asym : ∀ a b, better a b → ¬ better b a) :
    Reason better chosen ∧ ∀ u, Reason better u → u = chosen :=
  ⟨psr _ rfl, fun _ h => reason_unique asym h (psr _ rfl)⟩

end Leibniz
