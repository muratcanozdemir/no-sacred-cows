/-! *An Enquiry concerning Human Understanding*: shared vocabulary.

Nothing is declared with `axiom`. A theorem lists what it assumes. A history is
a run of yes/no observations: heads or tails, the bread nourished or did not. -/

namespace Hume

abbrev History := Nat → Bool

/-- `h` shows what `obs` showed at the first `n` trials. -/
def Agrees (n : Nat) (obs h : History) : Prop := ∀ i, i < n → h i = obs i

/-- Whatever was seen in `n` trials, either outcome can come next. -/
theorem extend (n : Nat) (obs : History) (b : Bool) :
    ∃ h : History, Agrees n obs h ∧ h n = b := by
  refine ⟨fun i => if i < n then obs i else b, fun i hi => ?_, ?_⟩
  · simp [hi]
  · simp

/-- The copy principle for one mind: every idea has its impression. -/
def Copy {P : Type} (idea impression : P → Prop) : Prop := ∀ p, idea p → impression p

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

end Hume
