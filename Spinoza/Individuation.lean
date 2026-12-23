import Spinoza.Models

/-! I, P5 by way of the modes: what the second horn of the demonstration needs.

The demonstration says that two substances of one attribute would have to be
distinguished (P4) by their attributes or by their affections; not by affections,
since substance is prior to its affections (P1), "depositis ergo affectionibus"
and considered in itself the substance is not distinguished by them. Garrett's
reply, as Nakamura (arXiv:2605.02331, section 2.3) reports it and leaves it
unformalised, reads "in and conceived through" strongly enough that two
substances sharing an attribute would have to host numerically distinct but
qualitatively identical systems of affections. This file states that route and
asks what it needs. It is a reconstruction in that spirit, not a statement of
Garrett's own argument, which we have not read (see `literature.md`).

Text (Gebhardt, <https://www.thelatinlibrary.com/spinoza.html>): D5 "Per modum
intelligo substantiae affectiones sive id quod in alio est, per quod etiam
concipitur"; P4 demonstration "extra intellectum nihil datur praeter substantias
earumque affectiones"; P21 "Omnia quae ex absoluta natura alicujus Dei attributi
sequuntur, semper et infinita existere debuerunt". -/

namespace Spinoza

variable (W : World)

/-- What is left of a thing when one forgets which substance it is in: its
qualitative nature. -/
structure Natures where
  Kind : Type
  kind : W.Thing → Kind
  /-- The kind of the infinite mode that follows from an attribute absolutely
  (I, P21), whatever substance bears the attribute. -/
  immediate : W.Attr → Kind

variable {W}

/-- A mode is in exactly one substance (D5, A1, with "substantiae affectiones"). -/
def HomeUnique : Prop :=
  ∀ m s t, ModeOf W m s → ModeOf W m t → s = t

/-- Modes of the same nature are the same mode: a numerical difference between
modes needs a qualitative one. This is the Leibnizian step, applied to modes. -/
def ModePII (N : Natures W) : Prop :=
  ∀ m n s t, ModeOf W m s → ModeOf W n t → N.kind m = N.kind n → m = n

/-- Each substance has, in each of its attributes, the mode that follows from that
attribute absolutely (I, P21). P21 is stated of God's attributes; for a rival
substance with the attribute it has to be assumed. -/
def ImmediateMode (N : Natures W) : Prop :=
  ∀ s a, Substance W s → W.has s a → ∃ m, ModeOf W m s ∧ N.kind m = N.immediate a

/-- **P5 by the modes.** Substances sharing an attribute each have its immediate
mode; modes of one nature are one mode (`ModePII`); a mode is in one substance
only (`HomeUnique`); so the substances are one. -/
theorem p5_by_modes (N : Natures W) (home : HomeUnique (W := W)) (pii : ModePII N)
    (imm : ImmediateMode N) : NoSharedAttribute W := by
  intro s t a hs ht hsa hta
  obtain ⟨m, hm, km⟩ := imm s a hs hsa
  obtain ⟨n, hn, kn⟩ := imm t a ht hta
  have e : m = n := pii m n s t hm hn (km.trans kn.symm)
  exact home m s t hm (e ▸ hn)

/-! ### Each of the three is needed -/

/-- Two substances with the same attribute, each with a mode of it, the modes
different only numerically: `HomeUnique` and `ImmediateMode` hold, `ModePII` does
not, and P5 fails. This is the "numerically distinct but qualitatively identical"
system of affections that the route has to rule out. -/
inductive Tw | sA | sB | mA | mB
  deriving DecidableEq

def twinHome : Tw → Tw
  | .sA => .sA
  | .sB => .sB
  | .mA => .sA
  | .mB => .sB

def twinsWithModes : World where
  Thing := Tw
  Attr := Unit
  isIn := fun x y => y = twinHome x
  conceivedThrough := fun x y => y = twinHome x
  causes := fun _ _ => False
  has := fun x _ => x = Tw.sA ∨ x = Tw.sB

theorem twinsWithModes_substance_iff (x : Tw) :
    Substance twinsWithModes x ↔ x = Tw.sA ∨ x = Tw.sB := by
  cases x <;> simp [Substance, twinsWithModes, twinHome]

theorem twinsWithModes_mode_iff (m x : Tw) :
    ModeOf twinsWithModes m x ↔ (m = Tw.mA ∧ x = Tw.sA) ∨ (m = Tw.mB ∧ x = Tw.sB) := by
  cases m <;> cases x <;> simp [ModeOf, twinsWithModes, twinHome]

def twinNatures : Natures twinsWithModes where
  Kind := Unit
  kind := fun _ => ()
  immediate := fun _ => ()

theorem twins_home : HomeUnique (W := twinsWithModes) := by
  intro m x y hx hy
  rcases (twinsWithModes_mode_iff m x).1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases (twinsWithModes_mode_iff m y).1 hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    first | (exact h2.trans h4.symm) | (subst h1; cases h3)

theorem twins_immediate : ImmediateMode twinNatures := by
  intro x _ hx _
  rcases (twinsWithModes_substance_iff x).1 hx with rfl | rfl
  · exact ⟨Tw.mA, (twinsWithModes_mode_iff _ _).2 (Or.inl ⟨rfl, rfl⟩), rfl⟩
  · exact ⟨Tw.mB, (twinsWithModes_mode_iff _ _).2 (Or.inr ⟨rfl, rfl⟩), rfl⟩

theorem twins_not_pii : ¬ ModePII twinNatures := by
  intro h
  have e : Tw.mA = Tw.mB :=
    h Tw.mA Tw.mB Tw.sA Tw.sB ((twinsWithModes_mode_iff _ _).2 (Or.inl ⟨rfl, rfl⟩))
      ((twinsWithModes_mode_iff _ _).2 (Or.inr ⟨rfl, rfl⟩)) rfl
  cases e

theorem twinsWithModes_refutes_p5 : ¬ NoSharedAttribute twinsWithModes := by
  intro h
  have e : Tw.sA = Tw.sB :=
    h Tw.sA Tw.sB () ((twinsWithModes_substance_iff _).2 (Or.inl rfl))
      ((twinsWithModes_substance_iff _).2 (Or.inr rfl)) (Or.inl rfl) (Or.inr rfl)
  cases e

/-- Without `HomeUnique`: one mode in both substances. `ModePII` and
`ImmediateMode` hold, P5 fails. Nothing in D5 or A1 says "in exactly one other". -/
inductive Sh | sA | sB | sM
  deriving DecidableEq

def sharedMode : World where
  Thing := Sh
  Attr := Unit
  isIn := fun x y => (x = y ∧ x ≠ Sh.sM) ∨ (x = Sh.sM ∧ y ≠ Sh.sM)
  conceivedThrough := fun x y => (x = y ∧ x ≠ Sh.sM) ∨ (x = Sh.sM ∧ y ≠ Sh.sM)
  causes := fun _ _ => False
  has := fun x _ => x = Sh.sA ∨ x = Sh.sB

theorem sharedMode_substance_iff (x : Sh) :
    Substance sharedMode x ↔ x = Sh.sA ∨ x = Sh.sB := by
  cases x <;> simp [Substance, sharedMode] <;> decide

theorem sharedMode_mode_iff (m x : Sh) :
    ModeOf sharedMode m x ↔ m = Sh.sM ∧ x ≠ Sh.sM := by
  cases m <;> cases x <;> simp [ModeOf, sharedMode]

def sharedNatures : Natures sharedMode where
  Kind := Unit
  kind := fun _ => ()
  immediate := fun _ => ()

theorem shared_pii : ModePII sharedNatures := by
  intro m n x y hx hy _
  rw [((sharedMode_mode_iff m x).1 hx).1, ((sharedMode_mode_iff n y).1 hy).1]

theorem shared_immediate : ImmediateMode sharedNatures := by
  intro x _ hx _
  have : x ≠ Sh.sM := by
    rcases (sharedMode_substance_iff x).1 hx with rfl | rfl <;> intro h <;> cases h
  exact ⟨Sh.sM, (sharedMode_mode_iff _ _).2 ⟨rfl, this⟩, rfl⟩

theorem shared_not_home : ¬ HomeUnique (W := sharedMode) := by
  intro h
  have e : Sh.sA = Sh.sB :=
    h Sh.sM Sh.sA Sh.sB ((sharedMode_mode_iff _ _).2 ⟨rfl, by decide⟩)
      ((sharedMode_mode_iff _ _).2 ⟨rfl, by decide⟩)
  cases e

theorem sharedMode_refutes_p5 : ¬ NoSharedAttribute sharedMode := by
  intro h
  have e : Sh.sA = Sh.sB :=
    h Sh.sA Sh.sB () ((sharedMode_substance_iff _).2 (Or.inl rfl))
      ((sharedMode_substance_iff _).2 (Or.inr rfl)) (Or.inl rfl) (Or.inr rfl)
  cases e

/-- Without `ImmediateMode`: the bare twins of `Models.lean`, no modes at all.
`HomeUnique` and `ModePII` hold vacuously, P5 fails. -/
theorem bare_twins_home : HomeUnique (W := twins) :=
  fun _ _ _ h _ => absurd h.2.1 h.1

theorem bare_twins_pii (N : Natures twins) : ModePII N :=
  fun _ _ _ _ h _ _ => absurd h.2.1 h.1

theorem bare_twins_not_immediate (N : Natures twins) : ¬ ImmediateMode N := by
  intro h
  obtain ⟨m, hm, _⟩ := h false () ⟨rfl, rfl, fun _ h => h.symm, fun _ h => h.symm⟩ trivial
  exact absurd hm.2.1 hm.1

/-! ### The three premises together are satisfiable -/

/-- One substance and one mode of its one attribute. -/
def oneWithMode : World where
  Thing := Bool
  Attr := Unit
  isIn := fun x y => (x = y ∧ x = false) ∨ (x = true ∧ y = false)
  conceivedThrough := fun x y => (x = y ∧ x = false) ∨ (x = true ∧ y = false)
  causes := fun _ _ => False
  has := fun x _ => x = false

theorem oneWithMode_substance_iff (x : Bool) :
    Substance oneWithMode x ↔ x = false := by
  cases x <;> simp [Substance, oneWithMode]

theorem oneWithMode_mode_iff (m x : Bool) :
    ModeOf oneWithMode m x ↔ m = true ∧ x = false := by
  cases m <;> cases x <;> simp [ModeOf, oneWithMode]

def oneNatures : Natures oneWithMode where
  Kind := Unit
  kind := fun _ => ()
  immediate := fun _ => ()

/-- So `p5_by_modes` is not vacuous: it applies to a world with a mode in it, and
there P5 holds. -/
theorem premises_consistent :
    HomeUnique (W := oneWithMode) ∧ ModePII oneNatures ∧ ImmediateMode oneNatures := by
  refine ⟨?_, ?_, ?_⟩
  · intro m x y hx hy
    rw [((oneWithMode_mode_iff m x).1 hx).2, ((oneWithMode_mode_iff m y).1 hy).2]
  · intro m n x y hx hy _
    rw [((oneWithMode_mode_iff m x).1 hx).1, ((oneWithMode_mode_iff n y).1 hy).1]
  · intro x _ hx _
    rw [(oneWithMode_substance_iff x).1 hx]
    exact ⟨true, (oneWithMode_mode_iff _ _).2 ⟨rfl, rfl⟩, rfl⟩

end Spinoza
