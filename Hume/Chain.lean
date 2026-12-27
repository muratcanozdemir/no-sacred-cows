import Hume.Basic

/-! *Treatise* 1.3.13 (Gutenberg 4705, lines 5412-5493): evidence that passes
through a long chain of arguments, and the objection from ancient history.

If belief is vivacity conveyed from an impression along a chain, each link loses
something, and "the evidence of all ancient history must now be lost". Hume's
answer: the links are all alike, so that "after we know one we know all of them".
Confidence is counted in hundredths, so that the arithmetic is exact. -/

namespace Hume.Ch

/-- Confidence after `n` links, each trusted `r` times in a hundred, when each is
a new thing to be known: they multiply. Kept as numerator over `100 ^ n`. -/
def distinctNum (r n : Nat) : Nat := r ^ n

/-- With a distinct reason to doubt at each link, confidence falls with each link
as long as each link is below certainty. -/
theorem falls_with_each_link (r n : Nat) (h : r < 100) (hr : 0 < r) :
    distinctNum r (n + 1) * 100 ^ n < distinctNum r n * 100 ^ (n + 1) := by
  simp only [distinctNum, Nat.pow_succ]
  have a : 0 < r ^ n := Nat.pow_pos hr
  have b : 0 < 100 ^ n := Nat.pow_pos (by decide)
  calc r ^ n * r * 100 ^ n = (r ^ n * 100 ^ n) * r := by
        rw [Nat.mul_right_comm]
    _ < (r ^ n * 100 ^ n) * 100 := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos a b)
    _ = r ^ n * (100 ^ n * 100) := by rw [Nat.mul_assoc]

/-- And it can fall below any half: at ninety-nine in a hundred, seventy distinct
links leave less than half. This is the force of the objection (and of the
"celebrated argument against the Christian religion" Hume says borrows it). -/
theorem long_chain_fades : 2 * distinctNum 99 70 < 100 ^ 70 := by decide

/-- Hume's answer: the links are of one kind, copyists and printers. Once one is
trusted, so are the rest: confidence is that of one link, however long the chain. -/
def uniformNum (r : Nat) (_n : Nat) : Nat := r

theorem uniform_chain_does_not_fade (r n m : Nat) : uniformNum r n = uniformNum r m := rfl

/-- The answer needs the links to be perfectly alike. If one link in the chain is
of a different kind, with its own doubt, the confidence falls by its factor: here
a different link at ninety in a hundred is one more factor. -/
theorem one_different_link_costs (r : Nat) :
    uniformNum r 1000 * 90 < uniformNum r 1000 * 100 ∨ r = 0 := by
  by_cases h : r = 0
  · exact Or.inr h
  · exact Or.inl (Nat.mul_lt_mul_of_pos_left (by decide) (by simp [uniformNum]; omega))

/-! #### 1.4.1: doubts about doubts

Hume (lines 6693-6716): each estimate of the faculty's fidelity is itself only
probable, so it weakens the first judgment, and is weakened by a fourth, "and so on
in infinitum: till at last there remain nothing of the original probability". And
"no finite object can subsist under a decrease repeated in infinitum".

Whether it does subsist depends on how large each new doubt is. -/

/-- Confidence after `n` reflex doubts, as a fraction `num / den`, the `k`th doubt
removing the fraction `1 / d k`. -/
def conf (d : Nat → Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | n + 1 => ((conf d n).1 * (d n - 1), (conf d n).2 * d n)

theorem conf_den_pos (d : Nat → Nat) (h : ∀ k, 2 ≤ d k) : ∀ n, 0 < (conf d n).2
  | 0 => by simp [conf]
  | n + 1 => by
    simp only [conf]; exact Nat.mul_pos (conf_den_pos d h n) (by have := h n; omega)

/-- Each doubt that removes something lowers confidence: strictly, at every level.
So "decreasing" is true however the doubts are sized. -/
theorem conf_strictly_falls (d : Nat → Nat) (h : ∀ k, 2 ≤ d k) (n : Nat)
    (hpos : 0 < (conf d n).1) :
    (conf d (n + 1)).1 * (conf d n).2 < (conf d n).1 * (conf d (n + 1)).2 := by
  simp only [conf]
  have hd := h n
  have hb := conf_den_pos d h n
  have : (d n - 1) < d n := by omega
  calc (conf d n).1 * (d n - 1) * (conf d n).2
      = ((conf d n).1 * (conf d n).2) * (d n - 1) := by rw [Nat.mul_right_comm]
    _ < ((conf d n).1 * (conf d n).2) * d n :=
        Nat.mul_lt_mul_of_pos_left this (Nat.mul_pos hpos hb)
    _ = (conf d n).1 * ((conf d n).2 * d n) := by rw [Nat.mul_assoc]

private theorem hundredths : ∀ n, 99 ^ n * (99 + n) ≤ 99 * 100 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := hundredths n
    have h1 : 99 * (99 + (n + 1)) ≤ 100 * (99 + n) := by omega
    calc 99 ^ (n + 1) * (99 + (n + 1)) = 99 ^ n * (99 * (99 + (n + 1))) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 99 ^ n * (100 * (99 + n)) := Nat.mul_le_mul_left _ h1
      _ = 99 ^ n * (99 + n) * 100 := by rw [Nat.mul_comm 100, Nat.mul_assoc]
      _ ≤ 99 * 100 ^ n * 100 := Nat.mul_le_mul_right _ ih
      _ = 99 * 100 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem conf_hundredth : ∀ n, conf (fun _ => 100) n = (99 ^ n, 100 ^ n)
  | 0 => rfl
  | n + 1 => by simp [conf, conf_hundredth n, Nat.pow_succ]

/-- If each doubt takes the same fraction, say a hundredth, confidence passes below
every share, one `k`th for any `k`: Hume's "nothing" for doubts that do not shrink. -/
theorem constant_doubt_reaches_nothing (k : Nat) :
    ∃ n, k * (conf (fun _ => 100) n).1 < (conf (fun _ => 100) n).2 := by
  refine ⟨99 * k, ?_⟩
  rw [conf_hundredth]
  have h := hundredths (99 * k)
  have e : 99 + 99 * k = 99 * (k + 1) := by omega
  rw [e, Nat.mul_left_comm] at h
  have h' : 99 ^ (99 * k) * (k + 1) ≤ 100 ^ (99 * k) := Nat.le_of_mul_le_mul_left h (by decide)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at h'
  have pos : 0 < 99 ^ (99 * k) := Nat.pow_pos (by decide)
  show k * 99 ^ (99 * k) < 100 ^ (99 * k)
  omega

private theorem fainter_bound : ∀ n,
    (conf (fun k => 2 ^ (k + 2)) n).2 * (2 ^ n + 1) ≤
      (conf (fun k => 2 ^ (k + 2)) n).1 * (2 * 2 ^ n)
  | 0 => by decide
  | n + 1 => by
    have ih := fainter_bound n
    obtain ⟨y, hy⟩ : ∃ y, 2 ^ n = y + 1 := ⟨2 ^ n - 1, by have := Nat.two_pow_pos n; omega⟩
    have e2 : 2 ^ (n + 2) = 4 * y + 4 := by rw [Nat.pow_add, hy]; omega
    have e1 : 2 ^ (n + 1) = 2 * y + 2 := by rw [Nat.pow_succ, hy]; omega
    have e3 : 4 * y + 4 - 1 = 4 * y + 3 := by omega
    simp only [conf, e1, e2, e3]
    rw [hy] at ih
    generalize (conf (fun k => 2 ^ (k + 2)) n).1 = a at *
    generalize (conf (fun k => 2 ^ (k + 2)) n).2 = b at *
    have key : b * (2 * y + 3) * (2 * y + 2) ≤ b * (y + 2) * (4 * y + 3) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have four : (2 : Nat) * 2 = 4 := rfl
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, four]
      omega
    have step : b * (2 * y + 3) * (2 * y + 2) ≤ a * (4 * y + 3) * (2 * y + 2) := by
      refine Nat.le_trans key ?_
      have := Nat.mul_le_mul_right (4 * y + 3) ih
      have e4 : y + 1 + 1 = y + 2 := by omega
      rw [e4] at this
      refine Nat.le_trans this (Nat.le_of_eq ?_)
      rw [show 2 * (y + 1) = 2 * y + 2 by omega, Nat.mul_right_comm]
    have := Nat.mul_le_mul_right 2 step
    have l : b * (4 * y + 4) * (2 * y + 2 + 1) = b * (2 * y + 3) * (2 * y + 2) * 2 := by
      rw [show 4 * y + 4 = (2 * y + 2) * 2 by omega, show 2 * y + 2 + 1 = 2 * y + 3 by omega]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have r : a * (4 * y + 3) * (2 * (2 * y + 2)) = a * (4 * y + 3) * (2 * y + 2) * 2 := by
      rw [Nat.mul_comm 2 (2 * y + 2), ← Nat.mul_assoc]
    rw [l, r]
    exact this

/-- If each doubt is fainter than the last, as Hume says later reflections are
("the action of the mind becomes forced and unnatural, and the ideas faint"),
removing a quarter, then an eighth, then a sixteenth, and so on, confidence stays
above a half after any number of doubts. -/
theorem fainter_doubt_keeps_belief (n : Nat) :
    (conf (fun k => 2 ^ (k + 2)) n).2 < 2 * (conf (fun k => 2 ^ (k + 2)) n).1 := by
  have h := fainter_bound n
  have pos : 0 < (conf (fun k => 2 ^ (k + 2)) n).2 :=
    conf_den_pos _ (fun k => by
      have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega) n
  generalize (conf (fun k => 2 ^ (k + 2)) n).1 = a at *
  generalize (conf (fun k => 2 ^ (k + 2)) n).2 = b at *
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ n)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [Nat.mul_comm 2 a, Nat.mul_assoc]
  omega

/-- So the step from "each doubt lowers it" to "all is lost" needs that the doubts
do not shrink. It is a premise about the size of the reflex doubts, which Hume
supplies for the first two or three and denies for the rest. -/
theorem lowering_does_not_give_nothing :
    (∀ n, 0 < (conf (fun k => 2 ^ (k + 2)) n).1 →
      (conf (fun k => 2 ^ (k + 2)) (n + 1)).1 * (conf (fun k => 2 ^ (k + 2)) n).2 <
        (conf (fun k => 2 ^ (k + 2)) n).1 * (conf (fun k => 2 ^ (k + 2)) (n + 1)).2) ∧
    ∀ n, (conf (fun k => 2 ^ (k + 2)) n).2 < 2 * (conf (fun k => 2 ^ (k + 2)) n).1 :=
  ⟨fun n h => conf_strictly_falls _ (fun k => by
      have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega) n h, fainter_doubt_keeps_belief⟩

end Hume.Ch
