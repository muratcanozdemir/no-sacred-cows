/-! Part II, P7: the order of ideas and the order of things. -/

namespace Spinoza

structure Correlation where
  Thing : Type
  Idea : Type
  idea : Thing → Idea
  causes : Thing → Thing → Prop
  /-- `depends i j`: knowing j depends on knowing i. -/
  depends : Idea → Idea → Prop

variable (C : Correlation)

/-- I, Axiom 4: a cause between things shows up between their ideas. -/
def IdeasFollowCauses : Prop :=
  ∀ x y, C.causes x y → C.depends (C.idea x) (C.idea y)

/-- The converse, which "the same order" also requires. -/
def CausesFollowIdeas : Prop :=
  ∀ x y, C.depends (C.idea x) (C.idea y) → C.causes x y

/-- Two things, no causes between them, ideas that all depend on each other. -/
def oneWay : Correlation where
  Thing := Bool
  Idea := Bool
  idea := id
  causes := fun _ _ => False
  depends := fun _ _ => True

/-- Axiom 4 gives one direction only, even with one idea per thing. -/
theorem axiom4_not_enough : IdeasFollowCauses oneWay ∧ ¬ CausesFollowIdeas oneWay :=
  ⟨fun _ _ h => h.elim, fun h => h true true trivial⟩

/-! The note to P7: a mode and its idea are one thing, expressed two ways. -/

/-- If everything is both mental and physical, and causing is a plain relation
between things, then "nothing mental causes anything physical" (II, P6) leaves
no causes at all. -/
theorem barrier_collapses {U : Type} (mental physical : U → Prop)
    (causes : U → U → Prop) (both : ∀ x, mental x ∧ physical x)
    (barrier : ∀ x y, mental x → physical y → ¬ causes x y) :
    ∀ x y, ¬ causes x y :=
  fun x y => barrier x y (both x).1 (both y).2

inductive Attribute | thought | extension

/-- The way out: causing is relative to an attribute. Parallelism is then a
further statement about the two relations. -/
def Parallel {U : Type} (causesUnder : Attribute → U → U → Prop) : Prop :=
  ∀ x y, causesUnder .thought x y ↔ causesUnder .extension x y

/-- One thing under two attributes does not by itself give the same order. -/
theorem identity_not_enough :
    ∃ causesUnder : Attribute → Unit → Unit → Prop, ¬ Parallel causesUnder :=
  ⟨fun a _ _ => a = .thought,
   fun h => Attribute.noConfusion ((h () ()).mp rfl)⟩

end Spinoza
