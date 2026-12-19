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



/-- §25: every quality of each idea perceived, none of them a power, and yet
each idea fixes the next. That ideas contain no power does not show they
produce nothing, unless producing is a quality contained. -/
theorem passivity_needs_power_quality :
    ∃ (quality : Nat → Nat → Prop) (power : Nat → Prop) (next : Nat → Nat),
      (∀ i q, quality i q → ¬ power q) ∧ (∀ i, next i ≠ i) :=
  ⟨fun i q => q = 2 * i, fun q => q % 2 = 1, (· + 1),
    fun i q (h : q = 2 * i) (odd : q % 2 = 1) => by omega, Nat.succ_ne_self⟩

/-- §26: a succession of ideas with no cause of any of them. -/
theorem uncaused_needs_a_premise :
    ∃ causes : Bool → Nat → Prop, ∀ i, ¬ ∃ s, causes s i :=
  ⟨fun _ _ => False, fun _ ⟨_, h⟩ => h⟩

/-- §29: that I do not will an idea does not show that I do not produce it,
unless all my producing is willing. -/
theorem unwilled_needs_all_willing :
    ∃ (wills produces : Unit → Unit → Prop), (∀ m i, ¬ wills m i) ∧ ∀ m i, produces m i :=
  ⟨fun _ _ => False, fun _ _ => True, fun _ _ => id, fun _ _ => trivial⟩


/-- §30: even a common cause for every *two* ideas does not give one cause of
all. Three spirits, three ideas, each spirit the author of two. -/
theorem pairwise_common_not_common :
    ∃ causes : Fin 3 → Fin 3 → Prop,
      (∀ i j, ∃ s, causes s i ∧ causes s j) ∧ ¬ ∃ s, ∀ i, causes s i := by
  refine ⟨fun s i => s ≠ i, by decide, by decide⟩

end Berkeley
