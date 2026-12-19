/-! The false promise, with the collapse of lending derived and not stipulated.

A lender faces `pool` borrowers it cannot tell apart. `liars` of them act on the
maxim. Each honest borrower brings `gain`, each liar costs `loss`. The lender
lends when it does not expect to lose. Nothing here says that promises fail when
all lie: that has to come out. -/

namespace Kant.Practice

/-- The lender still lends, so the false promise still gets money. -/
def Lends (pool gain loss liars : Nat) : Prop := liars * loss ≤ (pool - liars) * gain

/-- The exact condition: liars are no more than the share `gain/(gain+loss)`. -/
theorem lends_iff (pool gain loss liars : Nat) (h : liars ≤ pool) :
    Lends pool gain loss liars ↔ liars * (gain + loss) ≤ pool * gain := by
  have := Nat.mul_le_mul_right gain h
  unfold Lends
  rw [Nat.mul_add, Nat.sub_mul]
  omega

/-- If the maxim covers the whole pool, the lie gets nothing. -/
theorem universal_fails (pool gain loss : Nat) (some_ : 0 < pool) (costly : 0 < loss) :
    ¬ Lends pool gain loss pool := by
  unfold Lends
  rw [Nat.sub_self, Nat.zero_mul]
  exact Nat.not_le.2 (Nat.mul_pos some_ costly)

/-- What works for many works for fewer: there is one threshold, not several. -/
theorem lends_antitone (pool gain loss few many : Nat) (le : few ≤ many)
    (h : Lends pool gain loss many) : Lends pool gain loss few :=
  Nat.le_trans (Nat.mul_le_mul_right loss le)
    (Nat.le_trans h (Nat.mul_le_mul_right gain (Nat.sub_le_sub_left le pool)))

/-- The law Kant states covers only those who find themselves in need. If they are
few and the lender cannot see who they are, the universal false promise pays. -/
theorem universal_needs_common_need : ∃ pool gain loss inNeed : Nat,
    0 < inNeed ∧ inNeed < pool ∧ 0 < loss ∧ Lends pool gain loss inNeed :=
  ⟨10, 1, 5, 1, by decide, by decide, by decide, by unfold Lends; decide⟩

/-- If the lender can see who is in need, those are the whole pool it judges, and
the maxim fails however few they are. -/
theorem seen_need_fails (gain loss inNeed : Nat) (some_ : 0 < inNeed) (costly : 0 < loss) :
    ¬ Lends inNeed gain loss inNeed :=
  universal_fails inNeed gain loss some_ costly

end Kant.Practice
