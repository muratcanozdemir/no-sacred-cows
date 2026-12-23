/-
  Exchangeable priors and learning from experience.

  Read: Millican, PhD thesis (Leeds 1996), §§10.1-10.4 (the law of large numbers,
  the inverse problem, de Finetti's theorem and Millican's reply). De Finetti (1937),
  Hacking (1966, 1967) and Good (1969) are cited at second hand through it; none of
  them was read.

  A personalist who treats two events as exchangeable gives equal weight to 01 and
  10. The weights are a for 11, b for each of 01 and 10, and c for 00. Whether seeing
  the first event raises the chance of the second is fixed by the weights.
-/
namespace Hume.Ex

/-- Total weight of the four outcomes. -/
def total (a b c : Nat) : Nat := a + 2 * b + c

/-- The first event raises the chance of the second: `a / (a + b) > (a + b) / total`,
cross-multiplied. -/
def Learns (a b c : Nat) : Prop := (a + b) * (a + b) < a * total a b c

/-- No learning: the events are independent. -/
def Independent (a b c : Nat) : Prop := (a + b) * (a + b) = a * total a b c

/-- The first event lowers the chance of the second. -/
def Unlearns (a b c : Nat) : Prop := a * total a b c < (a + b) * (a + b)

instance (a b c : Nat) : Decidable (Learns a b c) := by unfold Learns; infer_instance
instance (a b c : Nat) : Decidable (Independent a b c) := by unfold Independent; infer_instance
instance (a b c : Nat) : Decidable (Unlearns a b c) := by unfold Unlearns; infer_instance

private theorem expand (a b c : Nat) :
    a * total a b c = a * a + 2 * (a * b) + a * c ∧
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  unfold total
  have h1 : a * (a + 2 * b + c) = a * a + a * (2 * b) + a * c := by
    rw [Nat.mul_add, Nat.mul_add]
  have h2 : a * (2 * b) = 2 * (a * b) := Nat.mul_left_comm a 2 b
  have h3 : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h4 : b * a = a * b := Nat.mul_comm b a
  constructor <;> omega

/-- Independence is `a * c = b * b`. -/
theorem independent_iff (a b c : Nat) : Independent a b c ↔ a * c = b * b := by
  unfold Independent
  obtain ⟨h1, h2⟩ := expand a b c
  rw [h1, h2]; omega

theorem learns_iff (a b c : Nat) : Learns a b c ↔ b * b < a * c := by
  unfold Learns
  obtain ⟨h1, h2⟩ := expand a b c
  rw [h1, h2]; omega

theorem unlearns_iff (a b c : Nat) : Unlearns a b c ↔ a * c < b * b := by
  unfold Unlearns
  obtain ⟨h1, h2⟩ := expand a b c
  rw [h1, h2]; omega

/-- Exchangeability does not by itself fix the direction of learning. All three
weightings below treat 01 and 10 alike. A prior that learns (4,1,4), one that is
independent (1,1,1), and one that unlearns (1,2,1) are all exchangeable. This is
why de Finetti's theorem does not deliver induction: the personalist's prior decides. -/
theorem exchangeable_priors_can_learn : Learns 4 1 4 := by decide
theorem exchangeable_priors_can_ignore : Independent 1 1 1 := by decide
theorem exchangeable_priors_can_unlearn : Unlearns 1 2 1 := by decide

/-- The one who is sure that the events are unconnected (independence) is
unmoved by any evidence: no exchangeable prior with `a * c = b * b` learns. -/
theorem independent_never_learns (a b c : Nat) (h : Independent a b c) : ¬ Learns a b c := by
  rw [independent_iff] at h; rw [learns_iff]; omega

/-- If the second moment of an indicator equals the cross moment (`a + b = a`, that
is `b = 0`), the two events are the same event: 01 and 10 have no weight. This is
perfect dependence, not independence. -/
theorem equal_moments_are_identity (a b : Nat) (h : a + b = a) : b = 0 := by omega

end Hume.Ex
