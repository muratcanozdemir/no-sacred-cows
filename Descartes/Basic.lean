/-! *Meditations on the First Philosophy*: shared vocabulary.

Nothing is declared with `axiom`. A theorem lists what it assumes. -/

namespace Descartes

/-- Certain at `w`: true in every situation that looks the same from inside.
`seen` gives what the thinker has to go on. -/
def Certain {W E : Type} (seen : W → E) (p : W → Prop) (w : W) : Prop :=
  ∀ v, seen v = seen w → p v

/-- A content that is true wherever it is thought. -/
def SelfVerifying {W : Type} (thought content : W → Prop) : Prop :=
  ∀ w, thought w → content w

/-- What can be got from what is in `base` by the rules. A rule is its premises
and its conclusion. Nothing is got that rests only on itself. -/
inductive Got {P : Type} (rules : List (List P × P)) (base : P → Prop) : P → Prop
  | base {p} : base p → Got rules base p
  | step {ps c} : (ps, c) ∈ rules → (∀ p ∈ ps, Got rules base p) → Got rules base c

/-- If nothing is given and every rule asks for something first, nothing is got. -/
theorem Got.empty {P : Type} {rules : List (List P × P)} {base : P → Prop}
    (none : ∀ p, ¬ base p) (needs : ∀ r ∈ rules, r.1 ≠ []) : ∀ p, ¬ Got rules base p := by
  intro p h
  induction h with
  | base g => exact none _ g
  | @step ps c mem _ ih =>
    cases ps with
    | nil => exact needs _ mem rfl
    | cons q _ => exact ih q (List.mem_cons_self ..)

end Descartes
