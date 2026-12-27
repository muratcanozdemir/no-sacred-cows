/-
  Harrod's argument for the probability of continuing uniformity.

  Read: Millican, PhD thesis (Leeds 1996), §§12.1-12.4. Harrod (1951, 1956),
  Blackburn (1973), Ayer and Popper are cited at second hand through it; none of
  their texts was read.

  A continuity lasts `L` units. At unit `x` the traveller predicts that it will
  continue for at least a tenth of what he has seen, that is, until `x + x/10`.
  The prediction succeeds exactly when `11 * x ≤ 10 * L`.
-/
namespace Hume.Ha

/-- The one-tenth extrapolation made at `x` is true of a continuity of length `L`. -/
def ok (L x : Nat) : Prop := 11 * x ≤ 10 * L

instance (L x : Nat) : Decidable (ok L x) := by unfold ok; infer_instance

/-- How many of the extrapolations made at units `1, ..., L` are true. -/
def successes (L : Nat) : Nat :=
  (((List.range L).map (· + 1)).filter (fun x => decide (ok L x))).length

private theorem count_le (m : Nat) : ∀ L,
    (((List.range L).map (· + 1)).filter (fun x => decide (x ≤ m))).length = min L m
  | 0 => by simp
  | L + 1 => by
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, count_le m L]
    by_cases h : L + 1 ≤ m <;> simp [h] <;> omega

/-- Ten of every eleven extrapolations come out true, whatever the length (rounded
down). -/
theorem ten_in_eleven (L : Nat) : successes L = 10 * L / 11 := by
  have h : (fun x => decide (ok L x)) = fun x => decide (x ≤ 10 * L / 11) := by
    funext x; unfold ok; exact decide_eq_decide.2 (by omega)
  rw [successes, h, count_le]
  omega

/-- The extrapolations form a queue. If a later one is true, so is every earlier
one. So the traveller's current extrapolation is true exactly when the series from
here on has any true member at all. -/
theorem queue (L x y : Nat) (hxy : x ≤ y) (hy : ok L y) : ok L x := by
  unfold ok at *; omega

theorem head_decides (L x : Nat) (hx : x ≤ L) :
    (∃ y, x ≤ y ∧ y ≤ L ∧ ok L y) ↔ ok L x :=
  ⟨fun ⟨y, hxy, _, hy⟩ => queue L x y hxy hy, fun h => ⟨x, Nat.le_refl x, hx, h⟩⟩

/-- Same rate, different outcome. Two continuities each have a ten-in-eleven
success rate (40 of 44 and 20 of 22). At unit 21 the extrapolation is true in the
first and false in the second. The rate does not bear on the case in hand. -/
theorem same_rate_different_outcome :
    successes 44 = 40 ∧ successes 22 = 20 ∧ ok 44 21 ∧ ¬ ok 22 21 := by decide

end Hume.Ha
