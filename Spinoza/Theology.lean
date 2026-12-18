import Spinoza.Combinations

/-! Of God: P6 corollary, P7, P11, P15, and the limits of P29 and P33.
Checked against the Elwes translation (Project Gutenberg 3800). -/

namespace Spinoza

variable (W : World)

/-- Everything has a cause (used in P8 note II and the second proof of P11). -/
def SufficientReason : Prop := ∀ x, ∃ y, W.causes y x

/-- Read off A1 and D5. It also assumes every chain of "being in" ends in a
substance, which neither states. -/
def Exhaustive : Prop := ∀ x, Substance W x ∨ ∃ s, Substance W s ∧ ModeOf W x s

/-- "Existence belongs to the nature of substance", read generously: every
non-empty collection of attributes is had by some substance. -/
def Plenitude : Prop :=
  ∀ F : W.Attr → Prop, (∃ a, F a) → ∃ s, Substance W s ∧ ∀ a, W.has s a ↔ F a

variable {W : World}

/-- P6 corollary, second proof: only A4 and D3, no appeal to P5. -/
theorem no_external_cause (a4 : CausalAxiom W) {s x : W.Thing} (hs : Substance W s)
    (h : W.causes x s) : x = s :=
  hs.2.2.2 x (a4 x s h)

/-- P7: a substance is its own cause. -/
theorem p7 (a4 : CausalAxiom W) (psr : SufficientReason W) {s : W.Thing}
    (hs : Substance W s) : W.causes s s := by
  obtain ⟨y, hy⟩ := psr s
  have e := no_external_cause a4 hs hy
  rw [e] at hy; exact hy

/-- P15: whatever is, is in God. -/
theorem p15 {g : W.Thing} (hg : Substance W g) (mono : ∀ s, Substance W s → s = g)
    (ex : Exhaustive W) : ∀ x, W.isIn x g := by
  intro x
  rcases ex x with hx | ⟨s, hs, hm⟩
  · rw [mono x hx]; exact hg.1
  · rw [← mono s hs]; exact hm.2.1

/-- If every possible substance exists, P5 fails as soon as there are two
attributes: the one-attribute substance stands beside God. -/
theorem plenitude_refutes_p5 (p : Plenitude W) (a b : W.Attr) (hab : a ≠ b) :
    ¬ NoSharedAttribute W := by
  intro h5
  obtain ⟨s, hs, es⟩ := p (fun x => x = a) ⟨a, rfl⟩
  obtain ⟨g, hg, eg⟩ := p (fun _ => True) ⟨a, trivial⟩
  have e : s = g := h5 s g a hs hg ((es a).2 rfl) ((eg a).2 trivial)
  have hb : b = a := (es b).1 (by rw [e]; exact (eg b).2 trivial)
  exact hab hb.symm

/-! ### P11: the universal premises do not produce a God -/

def void : World where
  Thing := Empty
  Attr := Nat
  isIn := fun _ _ => True
  conceivedThrough := fun _ _ => True
  causes := fun _ _ => True
  has := fun _ _ => True

theorem void_godless :
    AttrDiscernible void ∧ NoStrictInclusion void ∧ CausalAxiom void ∧
    SufficientReason void ∧ Exhaustive void ∧ ¬ GodExists void :=
  ⟨fun s => (nomatch s), fun s => (nomatch s), fun x => (nomatch x),
   fun x => (nomatch x), fun x => (nomatch x), fun ⟨g, _⟩ => (nomatch g)⟩

/-! ### P29 and P33: God does not fix which modes there are -/

/-- God (`none`) with one mode for each element of `M`. -/
def creation (M : Type) : World where
  Thing := Option M
  Attr := Nat
  isIn := fun _ y => y = none
  conceivedThrough := fun _ y => y = none
  causes := fun x _ => x = none
  has := fun x _ => x = none

theorem creation_god (M : Type) : Substance (creation M) none :=
  ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩

theorem creation_satisfies (M : Type) :
    GodExists (creation M) ∧ AttrDiscernible (creation M) ∧
    NoStrictInclusion (creation M) ∧ CausalAxiom (creation M) ∧
    SufficientReason (creation M) ∧ Exhaustive (creation M) := by
  have sub : ∀ s, Substance (creation M) s → s = none := fun _ hs => hs.1
  refine ⟨⟨none, creation_god M, fun _ => rfl⟩, ?_, ?_, fun _ _ h => h,
    fun _ => ⟨none, rfl⟩, ?_⟩
  · intro s t hs ht _
    rw [sub s hs, sub t ht]
  · intro s _ hs _ _ _ _
    exact sub s hs
  · intro x
    cases x with
    | none => exact Or.inl (creation_god M)
    | some m =>
      exact Or.inr ⟨none, creation_god M, Option.some_ne_none m, rfl, rfl⟩

/-- Same God and same premises, yet one world is empty of modes and one is not. -/
theorem modes_not_fixed :
    (∀ x : (creation Empty).Thing, x = none) ∧
    (∃ x : (creation Unit).Thing, x ≠ none) :=
  ⟨fun x => match x with
    | none => rfl
    | some m => (nomatch m),
   ⟨some (), Option.some_ne_none ()⟩⟩

end Spinoza
