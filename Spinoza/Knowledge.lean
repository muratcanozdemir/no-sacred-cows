/-! Part II, propositions 19 to 31: what a finite mind can know adequately. -/

namespace Spinoza

/-- No list holds every value of a one-to-one sequence. -/
theorem not_all_mem {α : Type} (l : List α) :
    ∀ f : Nat → α, (∀ i j, f i = f j → i = j) → ¬ ∀ n, f n ∈ l := by
  induction l with
  | nil => exact fun f _ h => nomatch h 0
  | cons a t ih =>
    intro f inj h
    by_cases hk : ∃ k, f k = a
    · obtain ⟨k, hk⟩ := hk
      refine ih (fun n => f (if n < k then n else n + 1)) (fun i j e => ?_) (fun n => ?_)
      · have := inj _ _ e
        split at this <;> split at this <;> omega
      · have hne : f (if n < k then n else n + 1) ≠ a := by
          intro e
          have := inj _ _ (e.trans hk.symm)
          split at this <;> omega
        exact (List.mem_cons.mp (h _)).resolve_left hne
    · exact ih f inj fun n =>
        (List.mem_cons.mp (h n)).resolve_left fun e => hk ⟨n, e⟩

structure Intellect where
  Idea : Type
  /-- `from_ p i`: God has idea i insofar as he has idea p (II, P9). -/
  from_ : Idea → Idea → Prop

variable (I : Intellect)

/-- One or more steps of causes. -/
inductive Prior : I.Idea → I.Idea → Prop
  | step {p i} : I.from_ p i → Prior p i
  | more {p q i} : Prior p q → I.from_ q i → Prior p i

/-- A mind has i adequately when i and all that i depends on are in it. -/
def Adequate (mind : I.Idea → Prop) (i : I.Idea) : Prop :=
  mind i ∧ ∀ p, Prior I p i → mind p

variable {I}

/-- II, P9 and no causal loops: a mind made of finitely many ideas has no
adequate idea of a particular thing. This covers its own body, its parts,
external bodies and their durations (P24, P25, P27, P30, P31). -/
theorem no_adequate (particular : I.Idea → Prop)
    (p9 : ∀ i, particular i → ∃ p, particular p ∧ I.from_ p i)
    (no_loop : ∀ i, ¬ Prior I i i)
    (mind : I.Idea → Prop) (ideas : List I.Idea) (finite : ∀ i, mind i → i ∈ ideas)
    {i : I.Idea} (hi : particular i) : ¬ Adequate I mind i := by
  intro h
  let next : {j // particular j} → {j // particular j} := fun j =>
    ⟨Classical.choose (p9 j.1 j.2), (Classical.choose_spec (p9 j.1 j.2)).1⟩
  have hn : ∀ j, I.from_ (next j).1 j.1 := fun j => (Classical.choose_spec (p9 j.1 j.2)).2
  let f : Nat → {j // particular j} := Nat.rec ⟨i, hi⟩ fun _ j => next j
  have fs : ∀ n, I.from_ (f (n + 1)).1 (f n).1 := fun n => hn (f n)
  have down : ∀ m k, Prior I (f (m + k + 1)).1 (f m).1 := by
    intro m k
    induction k generalizing m with
    | zero => exact .step (fs m)
    | succ k ih =>
      have e : m + (k + 1) + 1 = (m + 1) + k + 1 := by omega
      rw [e]; exact .more (ih (m + 1)) (fs m)
  have lt : ∀ a b, a < b → (f a).1 ≠ (f b).1 := by
    intro a b hab e
    have hb : a + (b - a - 1) + 1 = b := by omega
    have := down a (b - a - 1)
    rw [hb, ← e] at this
    exact no_loop _ this
  refine not_all_mem ideas (fun n => (f n).1) (fun a b e => ?_) (fun n => finite _ ?_)
  · rcases Nat.lt_trichotomy a b with h' | h' | h'
    · exact absurd e (lt a b h')
    · exact h'
    · exact absurd e.symm (lt b a h')
  · cases n with
    | zero => exact h.1
    | succ n =>
      have := down 0 n
      rw [Nat.zero_add] at this
      exact h.2 _ this

/-- With a causal loop, one idea can be adequate in a finite mind. -/
theorem loop_allows_adequate :
    ∃ (I : Intellect) (mind : I.Idea → Prop) (i : I.Idea), Adequate I mind i :=
  ⟨⟨Unit, fun _ _ => True⟩, fun _ => True, (), trivial, fun _ _ => trivial⟩

/-! ### P21 and P22: ideas of ideas in a finite mind -/

/-- If the mind has the idea of each of its ideas and is made of finitely many,
the series idea, idea of the idea, … must repeat. -/
theorem reflection_repeats {Idea : Type} (ideaOf : Idea → Idea)
    (mind : Idea → Prop) (closed : ∀ i, mind i → mind (ideaOf i))
    (ideas : List Idea) (finite : ∀ i, mind i → i ∈ ideas)
    {i : Idea} (hi : mind i) :
    ¬ ∀ a b : Nat, Nat.rec (motive := fun _ => Idea) i (fun _ j => ideaOf j) a =
      Nat.rec (motive := fun _ => Idea) i (fun _ j => ideaOf j) b → a = b := by
  intro inj
  refine not_all_mem ideas _ inj fun n => finite _ ?_
  induction n with
  | zero => exact hi
  | succ n ih => exact closed _ ih

end Spinoza
