import Spinoza.Theology

/-! P23, P27, P30, P31: infinite modes, determination, intellect. -/

namespace Spinoza

/-! ### P23: infinite modes and the attributes they come from -/

structure Flow where
  Item : Type
  isAttr : Item → Prop
  infiniteMode : Item → Prop
  /-- `gives p m`: m follows from p. -/
  gives : Item → Item → Prop

/-- Each infinite mode follows from an attribute or from another infinite mode. -/
def Sourced (F : Flow) : Prop :=
  ∀ m, F.infiniteMode m → ∃ p, F.gives p m ∧ (F.isAttr p ∨ F.infiniteMode p)

/-- m leads back to an attribute in finitely many steps. -/
inductive Grounded (F : Flow) : F.Item → Prop
  | direct (a m) : F.isAttr a → F.gives a m → Grounded F m
  | via (p m) : F.infiniteMode p → Grounded F p → F.gives p m → Grounded F m

/-- P23 holds if there is no infinite descent among sources. -/
theorem p23 {F : Flow} (s : Sourced F) (wf : WellFounded F.gives) :
    ∀ m, F.infiniteMode m → Grounded F m := by
  intro m
  induction wf.apply m with
  | intro m _ ih =>
    intro hm
    obtain ⟨p, hp, h | h⟩ := s m hm
    · exact .direct p m h hp
    · exact .via p m h (ih p hp h) hp

/-- Infinite modes each following from the next, with no attribute anywhere. -/
def ladder : Flow where
  Item := Nat
  isAttr := fun _ => False
  infiniteMode := fun _ => True
  gives := fun p m => p = m + 1

theorem p23_needs_wellfounded :
    Sourced ladder ∧ ∀ m, ¬ Grounded ladder m := by
  refine ⟨fun m _ => ⟨Nat.succ m, rfl, Or.inr trivial⟩, fun m h => ?_⟩
  induction h with
  | direct a m ha => exact ha
  | via p m _ _ _ ih => exact ih

/-! ### P27: what God has determined cannot undetermine itself -/

/-- A3 (a cause necessitates its effect) with a cause that exists in every world. -/
theorem p27 {World : Type} (cause determined : World → Prop)
    (a3 : ∀ w, cause w → determined w) (necessary : ∀ w, cause w) :
    ∀ w, determined w :=
  fun w => a3 w (necessary w)

/-- With a cause that might not have existed, A3 does not give it. -/
theorem p27_needs_necessary_cause :
    ∃ cause determined : Bool → Prop,
      (∀ w, cause w → determined w) ∧ ¬ ∀ w, determined w :=
  ⟨(· = true), (· = true), fun _ h => h,
   fun h => Bool.noConfusion (h false)⟩

/-! ### P30, P31: intellect -/

variable {W : World}

/-- P30, "and nothing else": each object of a true idea (A6) is God or a mode
of God. -/
theorem p30_nothing_else {g : W.Thing} (mono : ∀ s, Substance W s → s = g)
    (ex : Exhaustive W) {Idea : Type} (object : Idea → W.Thing) (i : Idea) :
    object i = g ∨ ModeOf W (object i) g := by
  rcases ex (object i) with h | ⟨s, hs, hm⟩
  · exact Or.inl (mono _ h)
  · rw [mono s hs] at hm; exact Or.inr hm

/-- P30, "must comprehend": A6 is satisfied by an intellect with no ideas. -/
theorem p30_not_all (x : W.Thing) :
    ∃ (Idea : Type) (object : Idea → W.Thing), ¬ ∃ i, object i = x :=
  ⟨Empty, fun i => (nomatch i), fun ⟨i, _⟩ => (nomatch i)⟩

/-- P31: an intellect that is not God himself is a mode of God. That it is not
God is the premise doing the work. -/
theorem p31 {g x : W.Thing}
    (mono : ∀ s, Substance W s → s = g) (ex : Exhaustive W) (ne : x ≠ g) :
    ModeOf W x g := by
  rcases ex x with h | ⟨s, hs, hm⟩
  · exact absurd (mono x h) ne
  · rw [mono s hs] at hm; exact hm

end Spinoza
