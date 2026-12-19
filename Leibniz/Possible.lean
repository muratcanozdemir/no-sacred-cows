import Leibniz.Basic

/-! §45 and §53: what is possible, and what is possible together.

`A` is the simple positive attributes. `Can has` says that a subject can have
just the attributes `has`. A positive concept is a set of attributes, with no
negation in it. -/

namespace Leibniz

/-- Some possible subject has all of `c`. -/
def Possible {A : Type} (Can : (A → Prop) → Prop) (c : A → Prop) : Prop :=
  ∃ has, Can has ∧ ∀ a, c a → has a

/-- §45's God: every perfection, with nothing denied. -/
def every {A : Type} : A → Prop := fun _ => True

/-- The dilemma. God is possible just when no two positive concepts, or any
number of them, exclude one another in a subject. So a ground for §45 is a
ground for there being nothing incompatible among purely positive natures. -/
theorem god_possible_iff_nothing_excludes {A : Type} (Can : (A → Prop) → Prop) :
    Possible Can every ↔
      ∀ (I : Type) (c : I → A → Prop), Possible Can (fun a => ∃ i, c i a) := by
  constructor
  · intro ⟨has, ok, all⟩ I c
    exact ⟨has, ok, fun a _ => all a trivial⟩
  · intro h
    obtain ⟨has, ok, all⟩ := h Unit (fun _ => every)
    exact ⟨has, ok, fun a _ => all a ⟨(), trivial⟩⟩

/-- Positive is not enough for possible: two colours, neither the negation of
the other, that nothing can have both of. -/
theorem positive_need_not_be_possible :
    ∃ Can : (Bool → Prop) → Prop,
      (∀ a, Possible Can (fun b => b = a)) ∧ ¬ Possible Can every := by
  refine ⟨fun has => ¬ (has true ∧ has false), fun a => ?_, ?_⟩
  · refine ⟨fun b => b = a, ?_, fun _ h => h⟩
    intro ⟨h, k⟩
    exact Bool.noConfusion (h.trans k.symm)
  · intro ⟨_, ok, all⟩
    exact ok ⟨all _ trivial, all _ trivial⟩

/-- The way out, for two subjects: an attribute only one thing in a world can
have. One subject can have every attribute, yet two that have this one cannot
exist together. The exclusion comes from a law on worlds, not from the
concepts. -/
theorem god_possible_yet_not_compossible :
    ∃ World : (Bool → Unit → Prop) → Prop,
      (∀ i, ∃ w, World w ∧ w i ()) ∧ ¬ ∃ w, World w ∧ w true () ∧ w false () := by
  refine ⟨fun w => ¬ (w true () ∧ w false ()), fun i => ?_, fun ⟨_, ok, h⟩ => ok h⟩
  refine ⟨fun j _ => j = i, ?_, rfl⟩
  intro ⟨h, k⟩
  exact Bool.noConfusion (h.trans k.symm)

end Leibniz
