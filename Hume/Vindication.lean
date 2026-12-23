/-
  Pragmatic vindication of induction and its rivals.

  Read: Millican, PhD thesis (Leeds 1996), §§7.1-7.6. Reichenbach, Salmon, Black
  and Strawson are cited at second hand through it; none of their texts was read.
  The point modelled is one Millican reports against the pragmatic route: the
  "asymptotic" rivals that agree with the straight rule in the long run and differ
  in the short run.
-/
namespace Hume.Vn

/-- A history of observations: `true` where the attribute was present. -/
abbrev History := List Bool

def count (h : History) : Nat := (h.filter id).length

/-- The straight rule: predict the attribute whenever it has been present in more
than half of the observations. -/
def straight (h : History) : Bool := decide (2 * count h > h.length)

/-- An asymptotic rival: refuses to predict the attribute until `k` observations
are in, then follows the straight rule. -/
def delayed (k : Nat) (h : History) : Bool :=
  if h.length < k then false else straight h

/-- Long run: every rival agrees with the straight rule once `k` observations are
in. So a limit-based vindication cannot tell them apart by what they converge to. -/
theorem agree_in_the_long_run (k : Nat) (h : History) (hk : k ≤ h.length) :
    delayed k h = straight h := by
  simp [delayed, Nat.not_lt.mpr hk]

/-- Short run: before `k` observations, the rival refuses where the straight rule
predicts. -/
theorem differ_in_the_short_run (k : Nat) (h : History) (hlt : h.length < k)
    (hs : straight h = true) : delayed k h ≠ straight h := by
  simp [delayed, hlt, hs]

/-- At any finite stage `n` there is a rival that disagrees with the straight rule
on every history of that length where the straight rule predicts the attribute.
No finite record can therefore show that the straight rule is the one to follow,
which is the difficulty Millican calls "the short run". -/
theorem no_finite_stage_discriminates (n : Nat) :
    ∃ k, ∀ h : History, h.length = n → straight h = true → delayed k h ≠ straight h :=
  ⟨n + 1, fun h hn hs => differ_in_the_short_run (n + 1) h (by omega) hs⟩

/-- A concrete case: after three observations, all with the attribute, the straight
rule predicts it and the rival delayed to four does not. -/
theorem three_observations : straight [true, true, true] = true ∧
    delayed 4 [true, true, true] = false := by decide

end Hume.Vn
