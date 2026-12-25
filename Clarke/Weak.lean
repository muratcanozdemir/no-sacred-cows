import Clarke.Basic

/-! # A weaker principle of sufficient reason

R. Gale and A. Pruss ("A new cosmological argument", *Religious Studies* 35,
1999) ask only that every truth *could* have had an explanation. G. Oppy (2000)
answered that this already gives the strong principle, and Gale and Pruss (2002)
conceded it. Both are known here from the Stanford Encyclopedia's *Cosmological
Argument*, section 7 (second hand). The point for Clarke: weakening the principle
does not by itself buy anything.

A proposition is a set of worlds, `W → Prop`; `Expl q p w` says that at `w`, `q`
explains `p`. -/

namespace Clarke
variable {W : Type} (Expl : (W → Prop) → (W → Prop) → W → Prop)

/-- What is explained is true. -/
def Factive : Prop := ∀ q p w, Expl q p w → p w
/-- What explains a conjunction explains its first conjunct. -/
def Distributes : Prop := ∀ (q p r : W → Prop) w, Expl q (fun v => p v ∧ r v) w → Expl q p w

/-- Every truth has an explanation. -/
def StrongPSR : Prop := ∀ p w, p w → ∃ q, Expl q p w
/-- Every truth could have had one. -/
def WeakPSR : Prop := ∀ (p : W → Prop) w, p w → ∃ q v, Expl q p v

/-- Apply the weak principle to "`p`, and nothing explains `p`". -/
theorem weak_psr_is_strong (f : Factive Expl) (d : Distributes Expl) (weak : WeakPSR Expl) :
    StrongPSR Expl := by
  intro p w hp
  refine Classical.byContradiction fun none => ?_
  obtain ⟨q, v, e⟩ := weak (fun u => p u ∧ ¬ ∃ q, Expl q p u) w ⟨hp, none⟩
  exact (f _ _ _ e).2 ⟨q, d _ _ _ _ e⟩

/-- Without distribution over conjunction the weak principle stays weak. Two
worlds, every truth explained wherever it holds, except that the necessary truth
is unexplained at one of them. -/
theorem weak_psr_needs_distribution :
    ∃ Expl : (Bool → Prop) → (Bool → Prop) → Bool → Prop,
      Factive Expl ∧ WeakPSR Expl ∧ ¬ StrongPSR Expl := by
  refine ⟨fun _ p w => p w ∧ ¬ ((∀ v, p v) ∧ w = true), fun _ _ _ h => h.1, ?_, ?_⟩
  · intro p w hp
    by_cases all : ∀ v, p v
    · exact ⟨p, false, all false, fun h => Bool.noConfusion h.2⟩
    · exact ⟨p, w, hp, fun h => all h.1⟩
  · intro strong
    obtain ⟨_, h⟩ := strong (fun _ => True) true trivial
    exact h.2 ⟨fun _ => trivial, rfl⟩

end Clarke
