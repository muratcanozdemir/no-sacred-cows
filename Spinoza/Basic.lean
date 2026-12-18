/-! Ethics, Part I: vocabulary and definitions.

Nothing is declared with `axiom`. Primitives are fields of `World` and
contested premises are named `Prop`s, so each theorem lists what it assumes. -/

namespace Spinoza

structure World where
  Thing : Type
  Attr : Type
  /-- `isIn x y`: x exists in y. -/
  isIn : Thing → Thing → Prop
  /-- `conceivedThrough x y`: the concept of x involves that of y. -/
  conceivedThrough : Thing → Thing → Prop
  causes : Thing → Thing → Prop
  /-- `has x a`: a constitutes the essence of x. -/
  has : Thing → Attr → Prop

variable (W : World)

/-- D3: what is in itself, and is conceived through itself (and nothing else). -/
def Substance (x : W.Thing) : Prop :=
  W.isIn x x ∧ W.conceivedThrough x x ∧
  (∀ y, W.isIn x y → y = x) ∧ (∀ y, W.conceivedThrough x y → y = x)

/-- D5: what is in, and conceived through, something else. -/
def ModeOf (m s : W.Thing) : Prop :=
  m ≠ s ∧ W.isIn m s ∧ W.conceivedThrough m s

/-- A4, in the one direction used here: an effect is conceived through its cause. -/
def CausalAxiom : Prop :=
  ∀ x y, W.causes x y → W.conceivedThrough y x

/-- Substances with the same attributes are identical. This is what the
demonstration of P5 gets from P4 after "setting aside" the modes. -/
def AttrDiscernible : Prop :=
  ∀ s t, Substance W s → Substance W t → (∀ a, W.has s a ↔ W.has t a) → s = t

/-- Hidden premise: a substance has at most one attribute. -/
def OneAttribute : Prop :=
  ∀ s a b, Substance W s → W.has s a → W.has s b → a = b

/-- P5: no two substances share an attribute. -/
def NoSharedAttribute : Prop :=
  ∀ s t a, Substance W s → Substance W t → W.has s a → W.has t a → s = t

end Spinoza
