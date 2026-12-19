import Leibniz.Basic

/-! §2 and §65: compounds and simple substances. `Part y x` says that `y` is a
proper part of `x`. -/

namespace Leibniz

def Simple {T : Type} (Part : T → T → Prop) (x : T) : Prop := ∀ y, ¬ Part y x

/-- `s` is reached from `x` by dividing finitely many times, perhaps none. -/
inductive Within {T : Type} (Part : T → T → Prop) : T → T → Prop
  | refl (x) : Within Part x x
  | step {s y x} : Within Part s y → Part y x → Within Part s x

/-- §2, repaired: if every course of division ends, everything has simples in
it. -/
theorem simples_of_division_ending {T : Type} {Part : T → T → Prop}
    (ends : WellFounded Part) (x : T) : ∃ s, Simple Part s ∧ Within Part s x := by
  induction x using ends.induction with
  | _ x ih =>
    by_cases h : ∃ y, Part y x
    · obtain ⟨y, hy⟩ := h
      obtain ⟨s, hs, w⟩ := ih y hy
      exact ⟨s, hs, .step w hy⟩
    · exact ⟨x, fun y hy => h ⟨y, hy⟩, .refl x⟩

/-- Matter as §65 has it: every portion is divided again. A portion is the list
of halvings that lead to it. -/
def Half (y x : List Bool) : Prop := ∃ b, y = b :: x

/-- §65: there are compounds (every portion is one) and no portion is simple. So
simples cannot be got from §2 by dividing matter. -/
theorem endless_division : ∀ x : List Bool, ¬ Simple Half x :=
  fun x h => h (true :: x) ⟨true, rfl⟩

end Leibniz
