/-! §3, §45 to §48: things while no one is looking. §124: finite extension. -/

namespace Berkeley

/-- §3 offers two senses of "exists": some spirit does perceive the thing, or
one might. §48 adds God. If God perceives whatever might be perceived, and
whatever is perceived might be, the two senses agree. -/
theorem god_closes_the_gap {M X : Type} (god : M)
    (perceives might : M → X → Prop)
    (actual_might : ∀ m x, perceives m x → might m x)
    (all : ∀ m x, might m x → perceives god x) (x : X) :
    (∃ m, perceives m x) ↔ (∃ m, might m x) :=
  ⟨fun ⟨m, h⟩ => ⟨m, actual_might m x h⟩, fun ⟨m, h⟩ => ⟨god, all m x h⟩⟩

/-- §124: only finitely many parts are ever perceived at once, yet every part
is perceived at some time, and there is no end of parts. "I cannot perceive
innumerable parts" must mean all together, or over all time. -/
theorem finite_at_each_time_not_in_all :
    ∃ perceived : Nat → Nat → Prop,
      (∀ t, ∃ N, ∀ p, perceived t p → p < N) ∧
      (∀ p, ∃ t, perceived t p) ∧ ¬ ∃ N, ∀ t p, perceived t p → p < N :=
  ⟨fun t p => p ≤ t, fun t => ⟨t+1, fun _ => Nat.lt_succ_of_le⟩,
    fun p => ⟨p, Nat.le_refl p⟩,
    fun ⟨N, h⟩ => Nat.lt_irrefl N (h N N (Nat.le_refl N))⟩

end Berkeley
