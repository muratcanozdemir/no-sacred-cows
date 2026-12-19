/-! *Groundwork of the Metaphysics of Morals*: shared vocabulary.

Nothing is declared with `axiom`. A theorem lists what it assumes. -/

namespace Kant

/-- A maxim tried out among agents of type `A`. A profile says who acts on it.
`possible` says whether the act can then be done at all, and `works` whether it
gets a given agent what they act for. -/
structure Maxim (A : Type) where
  possible : (A → Prop) → Prop
  works : (A → Prop) → A → Prop

/-- The maxim as a universal law. -/
def everyone {A : Type} : A → Prop := fun _ => True

/-- The agent alone makes the exception. -/
def lone {A : Type} (me : A) : A → Prop := fun a => a = me

variable {A : Type}

/-- Logical reading: under the law the act could not be done. -/
def Inconceivable (M : Maxim A) (law : A → Prop) : Prop := ¬ M.possible law

/-- Practical reading: under the law the act would not get me what I want. -/
def SelfDefeating (M : Maxim A) (law : A → Prop) (me : A) : Prop := ¬ M.works law me

/-- A false promise: there is something to exploit only while someone keeps
their word. -/
def falsePromise (A : Type) : Maxim A :=
  ⟨fun p => ∃ a, ¬ p a, fun p _ => ∃ a, ¬ p a⟩

/-- Ending one's own life to be rid of misery: it works whatever others do. -/
def suicide (A : Type) : Maxim A := ⟨fun _ => True, fun _ _ => True⟩

/-- An act that gets me what I want only if nobody else does it. Killing a rival
for a post has this form, and so has taking a public court at an hour when it is
empty. -/
def onlyIfAlone (A : Type) : Maxim A := ⟨fun _ => True, fun p me => ∀ a, p a → a = me⟩

end Kant
