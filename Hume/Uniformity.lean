/-
  Continuing uniformity: whether a long-lasting regularity is likely to last longer.

  Read: Millican, PhD thesis (Leeds 1996), §§11.1-11.6. Mackie (1979) is cited at
  second hand through it; his text was not read.

  A prior over how long a uniformity lasts is a list of weights, one per possible
  total duration `0, 1, 2, ...`. Having observed it last `t`, the chance that it
  lasts `p` more is the weight of durations at least `t + p` over the weight of
  durations at least `t`. Millican's criterion: a justification of induction must
  make that chance grow with `t`.
-/
namespace Hume.Un

/-- Weight of durations at least `n`. -/
def surv (u : List Nat) (n : Nat) : Nat := (u.drop n).sum

/-- Mackie's principle of tolerance: no duration gets probability zero. -/
def Tolerant (u : List Nat) : Prop := ∀ w ∈ u, 0 < w

/-- The chance of lasting `p` more rises when one more unit has been observed:
`surv (t+p) / surv t < surv (t+1+p) / surv (t+1)`, cross-multiplied. -/
def Improves (u : List Nat) (t p : Nat) : Prop :=
  surv u (t + p) * surv u (t + 1) < surv u (t + 1 + p) * surv u t

/-- The chance falls. -/
def Worsens (u : List Nat) (t p : Nat) : Prop :=
  surv u (t + 1 + p) * surv u t < surv u (t + p) * surv u (t + 1)

instance (u : List Nat) (t p : Nat) : Decidable (Improves u t p) := by
  unfold Improves; infer_instance
instance (u : List Nat) (t p : Nat) : Decidable (Worsens u t p) := by
  unfold Worsens; infer_instance

/-- A flat prior: every duration up to seven equally likely. -/
def flat : List Nat := [1, 1, 1, 1, 1, 1, 1, 1]

/-- A prior that favours short durations, with a long thin tail. -/
def front : List Nat := [10, 2, 1, 1, 1, 1, 1, 1, 1]

theorem flat_tolerant : Tolerant flat := by
  intro w hw; simp [flat] at hw; omega

theorem front_tolerant : Tolerant front := by
  intro w hw; simp [front] at hw; omega

/-- Under the flat prior the longer the uniformity has lasted, the less likely it
is to last a further unit, at every stage observed. That is counter-induction. -/
theorem flat_is_counter_inductive :
    Worsens flat 0 1 ∧ Worsens flat 1 1 ∧ Worsens flat 2 1 ∧ Worsens flat 3 1 := by
  decide

/-- Under the front-loaded prior it improves from the first to the second unit
observed, where the shortest durations have been ruled out. -/
theorem front_is_inductive_at_the_start : Improves front 0 1 := by decide

/-- Both priors are tolerant. Tolerance does not tell us which behaviour we get,
so the principle of tolerance cannot do the work Mackie assigns it. -/
theorem tolerance_does_not_decide :
    Tolerant flat ∧ Tolerant front ∧ Worsens flat 0 1 ∧ Improves front 0 1 :=
  ⟨flat_tolerant, front_tolerant, by decide, by decide⟩

end Hume.Un
