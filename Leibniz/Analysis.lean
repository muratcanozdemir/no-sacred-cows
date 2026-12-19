import Leibniz.Basic

/-! §33 and §36: necessary truths have a finite analysis, contingent ones an
endless one. A complete concept is taken here to be an endless row of small
inclinations, for or against. -/

namespace Leibniz

abbrev Concept := Nat → Bool

/-- A finite analysis proves `P` of `c`: some first `n` constituents settle it,
whatever the rest may be. -/
def FiniteProof (P : Concept → Prop) (c : Concept) : Prop :=
  ∃ n, ∀ d : Concept, (∀ k < n, d k = c k) → P d

/-- The balance never settles against: inclinations for turn up without end. -/
def Prevails (c : Concept) : Prop := ∀ n, ∃ m, n ≤ m ∧ c m = true

/-- Hawthorne and Cover's answer works: such a predicate has no finite proof,
whatever the concept. -/
theorem prevails_unprovable (c : Concept) : ¬ FiniteProof Prevails c := by
  intro ⟨n, h⟩
  have hd := h (fun k => if k < n then c k else false) (fun k hk => by simp [hk])
  obtain ⟨m, hm, t⟩ := hd n
  simp [show ¬ m < n by omega] at t

/-- Nor has its denial, so it is not necessarily false either. -/
theorem not_prevails_unprovable (c : Concept) :
    ¬ FiniteProof (fun d => ¬ Prevails d) c := by
  intro ⟨n, h⟩
  refine h (fun k => if k < n then c k else true) (fun k hk => by simp [hk]) ?_
  intro j
  exact ⟨n + j, by omega, by simp [show ¬ n + j < n by omega]⟩

/-- Rodriguez-Pereyra and Lodge's objection to it: each single inclination is
found after finitely many steps, so comes out necessary. -/
theorem each_inclination_provable (c : Concept) (k : Nat) :
    FiniteProof (fun d => d k = c k) c :=
  ⟨k + 1, fun _ h => h k (by omega)⟩

end Leibniz
