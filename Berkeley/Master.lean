/-! §22, §23 (and *Dialogues* I): the master argument.

`W` is the ways things might be, `X` the sensible things, `conceived w x` that
some mind then conceives `x`. `D w p` is that at `w` someone distinctly
conceives that `p`. Kearns's reading (2021); the collapse is his. -/

namespace Berkeley

variable {W X : Type}

/-- Distinct conception is truthful. -/
def Truthful (D : W → (W → Prop) → Prop) : Prop := ∀ w p, D w p → p w

/-- To conceive something of a thing is to conceive the thing. -/
def About (conceived : W → X → Prop) (D : W → (W → Prop) → Prop) : Prop :=
  ∀ w x (F : W → X → Prop), D w (fun v => F v x) → conceived w x

/-- What is so of a sensible thing could be distinctly conceived. -/
def Conceivable (D : W → (W → Prop) → Prop) : Prop :=
  ∀ w (x : X) (F : W → X → Prop), F w x → ∃ v, D v (fun u => F u x)

/-- The three premises leave nothing unconceived, anywhere. -/
theorem master (conceived : W → X → Prop) (D : W → (W → Prop) → Prop)
    (truth : Truthful D) (about : About conceived D)
    (dcp : Conceivable (X := X) D) : ∀ w x, conceived w x := by
  intro w x
  apply Classical.byContradiction
  intro h
  obtain ⟨v, hv⟩ := dcp w x (fun u y => ¬ conceived u y) h
  exact truth v _ hv (about v x (fun u y => ¬ conceived u y) hv)

/-- Without truthfulness the other two allow an unconceived thing: one may
conceive it as unconceived, and be wrong. This is the reply that confuses
nothing (Pitcher's distinction). -/
theorem master_needs_truthful :
    ∃ (conceived : Bool → Unit → Prop) (D : Bool → (Bool → Prop) → Prop),
      About conceived D ∧ Conceivable (X := Unit) D ∧ ∃ w x, ¬ conceived w x :=
  ⟨fun w _ => w = true, fun w _ => w = true,
    fun _ _ _ h => h, fun _ _ _ _ => ⟨true, rfl⟩, false, (), by decide⟩

/-- Without aboutness the other two allow it too. -/
theorem master_needs_about :
    ∃ (conceived : Bool → Unit → Prop) (D : Bool → (Bool → Prop) → Prop),
      Truthful D ∧ Conceivable (X := Unit) D ∧ ∃ w x, ¬ conceived w x :=
  ⟨fun _ _ => False, fun w p => p w, fun _ _ h => h,
    fun w _ _ h => ⟨w, h⟩, false, (), id⟩

/-- Contents cannot be bare propositions. If they are, aboutness makes one
distinct conception of anything a conception of everything. -/
theorem about_needs_structured_contents (conceived : W → X → Prop)
    (D : W → (W → Prop) → Prop) (about : About conceived D)
    (w : W) (p : W → Prop) (h : D w p) : ∀ x, conceived w x :=
  fun x => about w x (fun v _ => p v) h

/-- Narrow scope (Prior). `some x` is the content that `x` is unconceived,
`none` the content that something is. Distinctly conceiving the second is
truthful and conceives no particular thing. -/
theorem narrow_scope_survives :
    ∃ (conceived : Bool → Prop) (D : Option Bool → Prop),
      (∀ x, D (some x) → ¬ conceived x) ∧ (D none → ∃ x, ¬ conceived x) ∧
      (∀ x, D (some x) → conceived x) ∧ D none :=
  by
  refine ⟨fun _ => False, fun c => c = none, ?_, ?_, ?_, rfl⟩
  · intro _ h; cases h
  · intro _; exact ⟨true, id⟩
  · intro _ h; cases h

/-- The premise can be weakened so that the argument fails: what is so here
could be conceived, somewhere, to be so *here* (Edgington's reply to Fitch).
An unconceived thing remains. -/
theorem master_needs_shifted_content :
    ∃ (conceived : Bool → Unit → Prop) (D : Bool → (Bool → Prop) → Prop),
      Truthful D ∧
      (∀ w x (F : Bool → Unit → Prop), F w x → ∃ v, D v (fun _ => F w x)) ∧
      (∀ w x (F : Bool → Unit → Prop) u, D w (fun _ => F u x) → conceived w x) ∧
      ∃ w x, ¬ conceived w x :=
  ⟨fun w _ => w = true, fun w p => w = true ∧ p w,
    fun _ _ h => h.2, fun _ _ _ h => ⟨true, rfl, h⟩,
    fun _ _ _ _ h => h.1, false, (), by decide⟩

end Berkeley
