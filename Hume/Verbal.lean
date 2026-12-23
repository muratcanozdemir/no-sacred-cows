import Hume.Basic

/-! *Dialogues* Part XII (Gutenberg 4583, lines 3089-3252).

Philo's two last arguments: that the quarrel between theist and atheist is "merely
verbal", being about a degree that admits "not of any exact mensuration"; and that
the weakest constant motive prevails over the greatest intermittent one, "because
no strokes or blows can be repeated with such constancy as attraction". -/

namespace Hume.V

/-- The degree of analogy between the first principle of order and human thought,
in hundredths. -/
abbrev Analogy := Nat

/-- The theist: the difference is very great, so the analogy is at most a tenth. -/
def Theist (a : Analogy) : Prop := a ≤ 10

/-- The atheist, who is "only nominally so": there is some remote analogy. -/
def Atheist (a : Analogy) : Prop := 0 < a

/-- Both claims are true of the same degrees: any analogy from one hundredth to a
tenth. Their disagreement, if there is one, is not about which degree it is. -/
theorem both_hold (a : Analogy) (h₁ : 1 ≤ a) (h₂ : a ≤ 10) : Theist a ∧ Atheist a :=
  ⟨h₂, h₁⟩

/-- Nothing in the two claims picks one degree: two different degrees satisfy both. -/
theorem no_single_degree : ∃ a b : Analogy, a ≠ b ∧ Theist a ∧ Atheist a ∧ Theist b ∧ Atheist b :=
  ⟨1, 10, by decide, by simp [Theist], by simp [Atheist], by simp [Theist], by simp [Atheist]⟩

/-- The dispute turns real only if one side names a bound the other denies. The
atheist who says "at least a fifth" does contradict the theist: the claims then
share no degree. -/
theorem a_bound_makes_it_real : ∀ a : Analogy, ¬ (Theist a ∧ 20 ≤ a) := by
  intro a h; obtain ⟨h₁, h₂⟩ := h; have a₁ : (a : Nat) ≤ 10 := h₁
  have a₂ : 20 ≤ (a : Nat) := h₂
  exact absurd (Nat.le_trans a₂ a₁) (by decide)

/-! #### Constancy against force -/

/-- A great impulse of 100 once in a thousand ticks, against a gravity of 1 on every
tick. The total pulled after `t` ticks. -/
def impulse (t : Nat) : Nat := 100 * (t / 1000 + 1)
def gravity (t : Nat) : Nat := t

/-- At the start the impulse is the greater... -/
theorem impulse_leads_first : gravity 0 < impulse 0 := by decide

/-- ...and for ever after two hundred ticks gravity has pulled at least as much:
"the smallest gravity will, in the end, prevail above a great impulse". -/
theorem gravity_prevails (t : Nat) (h : 200 ≤ t) : impulse t ≤ gravity t := by
  unfold impulse gravity; omega

/-- It prevails because it never lets up. A pull of 1 only once in a thousand ticks
never catches the impulse: at every time it has pulled less. -/
theorem sparse_does_not_prevail (t : Nat) : t / 1000 * 1 < impulse t := by
  unfold impulse; omega

end Hume.V
