import Anselm.Basic

/-! # Reply IX: who thinks it, thinks what cannot fail to be

Latin: *Responsio* IX: "maius vero cogitat qui hoc cogitat [quod non potest non
esse], quam qui cogitat quod possit non esse ... Quapropter necesse est esse quod
cogitat; quia quidquid non esse potest, non est quod cogitat." Translation:
S. N. Deane (1903).

`ThoughtAs o P`: someone conceiving `o` conceives it as having `P`. The step from
"is thought as unable not to be" to "is unable not to be" is the step from content
to object. -/

namespace Anselm

section Content
variable {α : Type} (ThoughtAs : α → (α → Prop) → Prop) (NF E : α → Prop)

/-- What is thought as `P` is `P`: thinking is factive for that content. -/
def Factive (P : α → Prop) : Prop := ∀ o, ThoughtAs o P → P o

/-- IX, with the factivity premise: what is thought as unable to fail to be
exists, since what cannot fail to be is real. -/
theorem ix_valid (f : Factive ThoughtAs NF) (real : ∀ o, NF o → E o) (o : α)
    (t : ThoughtAs o NF) : E o :=
  real o (f o t)

/-- Without it, the denier's thought has the content and the object lacks it. -/
theorem ix_needs_factivity :
    ∃ (T : Unit → (Unit → Prop) → Prop) (NF E : Unit → Prop),
      (∀ o, NF o → E o) ∧ T () NF ∧ ¬ E () :=
  ⟨fun _ _ => True, fun _ => False, fun _ => False, fun _ h => h, trivial, fun h => h⟩

/-- For the thing in question the premise is the conclusion: if what exists
cannot fail to be, factivity at `o` is existence of `o`. -/
theorem factivity_is_the_conclusion (o : α) (t : ThoughtAs o NF)
    (real : NF o → E o) (stays : E o → NF o) :
    (ThoughtAs o NF → NF o) ↔ E o :=
  ⟨fun f => real (f t), fun e _ => stays e⟩

end Content

end Anselm
