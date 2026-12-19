import Spinoza.Knowledge

/-! Part II, propositions 38 to 43: adequate ideas, on the reading of
`Knowledge.lean` (an idea is adequate in a mind when all it depends on is there). -/

namespace Spinoza

variable {I : Intellect}

/-- P38, P39, P47: an idea every mind has, and which depends on nothing, is
adequate in every mind. -/
theorem p38 (mind : I.Idea → Prop) {c : I.Idea} (had : mind c)
    (independent : ∀ p, ¬ Prior I p c) : Adequate I mind c :=
  ⟨had, fun p h => absurd h (independent p)⟩

/-- But a common notion cannot be caused by any idea of a particular thing, such
as an idea of an affection of the body, or a finite mind lacks it adequately. -/
theorem p38_not_from_particulars (particular : I.Idea → Prop)
    (p9 : ∀ i, particular i → ∃ p, particular p ∧ I.from_ p i)
    (no_loop : ∀ i, ¬ Prior I i i)
    (mind : I.Idea → Prop) (ideas : List I.Idea) (finite : ∀ i, mind i → i ∈ ideas)
    {p c : I.Idea} (hp : particular p) (cause : I.from_ p c) :
    ¬ Adequate I mind c := by
  intro h
  refine no_adequate particular p9 no_loop mind ideas finite hp
    ⟨h.2 p (.step cause), fun q hq => h.2 q (.more hq cause)⟩

/-- P40: what follows from adequate ideas is adequate. -/
theorem p40 (mind : I.Idea → Prop) {i : I.Idea} (had : mind i)
    (from_adequate : ∀ p, I.from_ p i → Adequate I mind p) : Adequate I mind i := by
  refine ⟨had, fun p h => ?_⟩
  cases h with
  | step h => exact (from_adequate _ h).1
  | more h₁ h₂ => exact (from_adequate _ h₂).2 _ h₁

/-- P43: if with each adequate idea the mind has an adequate idea of it, a
finite mind's series of such ideas must repeat. -/
theorem p43_repeats (mind : I.Idea → Prop) (ideaOf : I.Idea → I.Idea)
    (p43 : ∀ i, Adequate I mind i → Adequate I mind (ideaOf i))
    (ideas : List I.Idea) (finite : ∀ i, mind i → i ∈ ideas)
    {i : I.Idea} (hi : Adequate I mind i) :
    ¬ ∀ a b : Nat, Nat.rec (motive := fun _ => I.Idea) i (fun _ j => ideaOf j) a =
      Nat.rec (motive := fun _ => I.Idea) i (fun _ j => ideaOf j) b → a = b :=
  reflection_repeats ideaOf (Adequate I mind) p43 ideas
    (fun j h => finite j h.1) hi

end Spinoza
