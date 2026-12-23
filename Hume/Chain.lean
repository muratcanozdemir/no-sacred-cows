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

/-- If each doubt takes the same fraction, say a hundredth, confidence passes below
a half: Hume's conclusion for doubts that do not shrink. -/
theorem constant_doubt_reaches_nothing :
    let c := conf (fun _ => 100) 70
    2 * c.1 < c.2 := by decide

/-- If each doubt is fainter than the last, as Hume says later reflections are
("the action of the mind becomes forced and unnatural, and the ideas faint"),
removing half, then a quarter, then an eighth, and so on, confidence does not fall
below a half after thirty doubts, and each further doubt takes less. This is
checked for these thirty; not proved for every level. -/
theorem fainter_doubt_keeps_belief :
    let c := conf (fun k => 2 ^ (k + 2)) 30
    c.2 < 2 * c.1 := by decide

/-- So the step from "each doubt lowers it" to "all is lost" needs that the doubts
do not shrink. It is a premise about the size of the reflex doubts, which Hume
supplies for the first two or three and denies for the rest. -/
theorem lowering_does_not_give_nothing :
    (∀ n, 0 < (conf (fun k => 2 ^ (k + 2)) n).1 →
      (conf (fun k => 2 ^ (k + 2)) (n + 1)).1 * (conf (fun k => 2 ^ (k + 2)) n).2 <
        (conf (fun k => 2 ^ (k + 2)) n).1 * (conf (fun k => 2 ^ (k + 2)) (n + 1)).2) ∧
    (conf (fun k => 2 ^ (k + 2)) 30).2 < 2 * (conf (fun k => 2 ^ (k + 2)) 30).1 :=
  ⟨fun n h => conf_strictly_falls _ (fun k => by
      have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega) n h, fainter_doubt_keeps_belief⟩

end Hume.Ch
