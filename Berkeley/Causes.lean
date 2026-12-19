/-! §25 to §30, §146: what produces the ideas of sense. -/

namespace Berkeley

/-- Some rule takes each idea in the stream to the one that follows it just
when no idea is ever followed by two different ones. So the bare succession of
ideas does not show that they produce nothing: §25's appeal to what is
perceived *in* an idea has to carry that. -/
theorem rule_iff_same_successor {I : Type} [Nonempty I] (s : Nat → I) :
    (∃ f : I → I, ∀ n, s (n+1) = f (s n)) ↔
      (∀ m n, s m = s n → s (m+1) = s (n+1)) := by
  constructor
  · intro ⟨f, hf⟩ m n h
    rw [hf m, hf n, h]
  · intro h
    classical
    refine ⟨fun i => if e : ∃ n, s n = i then s (e.choose + 1) else Classical.ofNonempty, ?_⟩
    intro n
    have e : ∃ m, s m = s n := ⟨n, rfl⟩
    simp only [dite_eq_left e]
    exact (h _ _ e.choose_spec).symm

/-- If no idea recurs, there is always such a rule. -/
theorem fresh_stream_has_rule {I : Type} [Nonempty I] (s : Nat → I)
    (fresh : ∀ m n, s m = s n → m = n) : ∃ f : I → I, ∀ n, s (n+1) = f (s n) :=
  (rule_iff_same_successor s).2 fun m n h => by rw [fresh m n h]

/-- §29 from every idea's having some spirit for its cause, to one cause of
them all: the premises allow two. -/
theorem each_caused_not_one_cause :
    ∃ causes : Bool → Nat → Prop,
      (∀ i, ∃ s, causes s i) ∧ ¬ ∃ s, ∀ i, causes s i := by
  refine ⟨fun s i => s = (i % 2 == 0), fun i => ⟨_, rfl⟩, fun ⟨s, h⟩ => ?_⟩
  have a : s = true := h 0
  have b : s = false := h 1
  exact Bool.noConfusion (a.symm.trans b)

/-- Bennett's two senses of "depends": every idea had by a mind, none caused by
one. -/
theorem owned_not_caused :
    ∃ (has causes : Unit → Unit → Prop),
      (∀ i, ∃ m, has m i) ∧ ∀ i m, ¬ causes m i :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ => ⟨(), trivial⟩, fun _ _ => id⟩

end Berkeley
