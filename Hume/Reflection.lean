/-
  Treatise 1.4.1: does higher-order doubt reach the first-order answer?

  Read: Millican, "Hume's Pivotal Argument, and His Supposed Obligation of Reason"
  (Hume Studies 44, 2018), §§1-6. Reid, MacNabb, Morris, Allison and Wilson are
  cited at second hand through it.

  The quadratic equation: one preferred answer with reliability `r` per cent, and
  `k` rival answers sharing the remaining `100 - r` per cent equally.
-/
namespace Hume.Rf

/-- The preferred answer stays the most probable answer: its probability `r`
exceeds each rival's share `(100 - r) / k`, cross-multiplied. -/
def Preferred (k r : Nat) : Prop := 100 - r < r * k

instance (k r : Nat) : Decidable (Preferred k r) := inferInstanceAs (Decidable (100 - r < r * k))

/-- Level-3 reflection revises the level-2 estimate (95 to 92, say). As long as the
revised reliability stays above `100 / (k + 1)` per cent, the preferred answer is
unchanged: the revision does not reach the first-order solution (Millican §6). -/
theorem revision_keeps_the_answer (k r r' : Nat) (hr : r ≤ 100)
    (h : 100 < (k + 1) * r') (hr' : r' ≤ 100) : Preferred k r' := by
  unfold Preferred
  have e : (k + 1) * r' = k * r' + r' := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : r' * k = k * r' := Nat.mul_comm r' k
  omega

/-- With ten rival answers any reliability above 9 per cent keeps it; 92 and 95
both do, so moving from one to the other leaves the solution as it was. -/
theorem ninety_five_to_ninety_two : Preferred 10 95 ∧ Preferred 10 92 := by decide

/-- Hume's step needs more: that each higher doubt lowers the first-order
credence *to nothing*, not merely lowers it. Reliability can fall at every level
and still stay above the threshold, if the falls shrink (here halving): the sum of
the falls is bounded. The threshold is 10; start at 95, fall by 40, 20, 10, 5, 2, ... -/
def falls : Nat → Nat
  | 0 => 95
  | n + 1 => falls n - (40 / 2 ^ n)

/-- Total fall is at most 80, from any starting level, so reliability never goes
below 15. This is what "the falls must shrink" buys; Hume gives no argument that they
do not. -/
theorem falls_bounded : ∀ n, 15 ≤ falls n := by
  have h : ∀ n, falls n ≥ 15 + 2 * (40 / 2 ^ n) := by
    intro n
    induction n with
    | zero => simp [falls]
    | succ n ih =>
      simp only [falls]
      have h1 : 40 / 2 ^ (n + 1) = (40 / 2 ^ n) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      omega
  intro n; have := h n; omega

end Hume.Rf
