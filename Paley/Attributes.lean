import Paley.Basic

/-! # Chapters VI, XXII to XXVI: the cumulative argument, laws, unity, goodness

Paley, *Natural Theology* (1802), the archive.org scan (OCR corrected by hand, read in
full): chapter VI, "The argument cumulative"; XXII, astronomy; XXIII, "Of the personality
of the Deity"; XXIV, the natural attributes; XXV, unity; XXVI, goodness.

VI: "The proof is not a conclusion which lies at the end of a chain of reasoning, of which
chain each instance of contrivance is only a link ... The eye proves it without the ear; the
ear without the eye ... no future consideration can detract any thing from the force of the
example."

XXIII: "Nothing contrived can, in a strict and proper sense, be eternal, forasmuch as the
contriver must have existed before the contrivance." "A law presupposes an agent."

XXV: "the whole argument for the divine unity goes no further than to a unity of counsel ...
no arguments which we are in possession of exclude the ministry of subordinate agents."

XXVI: "the design of the contrivance is beneficial" and "the Deity has superadded pleasure to
animal sensations beyond what was necessary for any other purpose, or when the purpose ...
might have been effected by the operation of pain." -/

namespace Paley

/-! ### VI: each example proves it alone -/

section Cumulative

/-- If an instance entails a contriver, other facts cannot take that away: entailment is
monotone, as Paley says. -/
theorem entailed_stays (E F C : Prop) (h : E → C) : E ∧ F → C := fun ⟨e, _⟩ => h e

/-- Read as evidence rather than entailment, a further fact can take it away. Odds for
design to against it: prior 1:1; the eye multiplies them by 9; disorder elsewhere
multiplies them by 1/9. The share for design falls from nine tenths to a half. -/
theorem evidence_can_detract_not_entail :
    let after_eye_d := 1 * 9
    let after_eye_n := 1 * 1
    let after_both_d := 1 * 9 * 1
    let after_both_n := 1 * 1 * 9
    after_both_d * (after_eye_d + after_eye_n) < after_eye_d * (after_both_d + after_both_n) :=
  by decide

end Cumulative

/-! ### XXIII: the contriver before the contrivance -/

section Eternal
variable {α : Type} (Contrives : α → α → Prop) (Before : α → α → Prop)

/-- "The contriver must have existed before the contrivance": in time. -/
def ContriverEarlier : Prop := ∀ x y, Contrives x y → Before x y

/-- Then nothing contrived is at the start of time or without a beginning: it has
something earlier. -/
theorem contrived_has_earlier (e : ContriverEarlier Contrives Before) (y : α)
    (c : ∃ x, Contrives x y) : ∃ x, Before x y :=
  let ⟨x, h⟩ := c
  ⟨x, e x y h⟩

/-- If the contriver is prior only in dependence, as the foot is to the footprint it
makes, an everlasting contrived thing breaks nothing. -/
theorem contrived_not_eternal_needs_temporal_priority :
    ∃ (Contrives Before : Unit → Unit → Prop), Contrives () () ∧ (∀ x y, ¬ Before x y) ∧
      ¬ ContriverEarlier Contrives Before :=
  ⟨fun _ _ => True, fun _ _ => False, trivial, fun _ _ h => h, fun e => e () () trivial⟩

end Eternal

/-! ### XXIII: a law presupposes an agent -/

section Laws
variable {α : Type} (Law : Nat → Prop) (Acts : α → Nat → Prop) (Mind : α → Prop)

/-- "A law presupposes an agent, for it is only the mode according to which an agent
proceeds." -/
def LawNeedsAgent : Prop := ∀ L, Law L → ∃ a, Acts a L

/-- An agent that is only a power in things: a law with its agent and no mind. The step
from "a power at the centre" to a mind is a further premise, that arranging the powers
demands intelligence. -/
theorem power_agent_needs_mind :
    ∃ (Law : Nat → Prop) (Acts : Unit → Nat → Prop) (Mind : Unit → Prop),
      LawNeedsAgent Law Acts ∧ ¬ ∃ a, Mind a :=
  ⟨fun _ => True, fun _ _ => True, fun _ => False, fun _ _ => ⟨(), trivial⟩, fun ⟨_, h⟩ => h⟩

end Laws

/-! ### XXII: laws within narrow limits -/

section NarrowLimits

/-- Among endlessly many possible laws, equal weight to each cannot be a probability: any
fixed positive weight overruns every bound. -/
theorem endless_laws_needs_a_measure (weight : Nat) (pos : 1 ≤ weight) (bound : Nat) :
    ∃ n : Nat, bound < n * weight :=
  ⟨bound + 1, by
    have : bound + 1 ≤ (bound + 1) * weight := Nat.le_mul_of_pos_right _ pos
    omega⟩

end NarrowLimits

/-! ### XXV: unity of counsel -/

section Unity
variable {D P : Type} (plan : D → P)

/-- Uniformity of plan is shown by two designers and one plan. Paley concedes the point:
it goes no further than unity of counsel. -/
theorem one_designer_needs_more_than_uniformity :
    ∃ (plan : Bool → Unit), (∀ a b, plan a = plan b) ∧ ∃ a b : Bool, a ≠ b :=
  ⟨fun _ => (), fun _ _ => rfl, true, false, by decide⟩

/-- Nor does it need a designer: a plan copied from one ancestor to its descendants is
the same down the line. -/
theorem uniform_by_copying (copy : Nat → Nat → Prop) (plan : Nat → P)
    (inherits : ∀ a b, copy a b → plan a = plan b) (a b c : Nat) (h1 : copy a b)
    (h2 : copy b c) : plan a = plan c :=
  (inherits a b h1).trans (inherits b c h2)

end Unity

/-! ### XXVI: goodness -/

section Goodness

/-- What a designer is after. -/
inductive Aim
  | survival
  | happiness

/-- Whether using a function is pleasant. A designer of happiness makes it so outright; one
of survival alone attaches pleasure to what keeps the animal alive, and to nothing else. -/
def pleasant (keepsAlive : Nat → Bool) : Aim → Nat → Bool
  | .survival, f => keepsAlive f
  | .happiness, _ => true

/-- On every function that keeps its bearer alive the two designers leave the same trace:
two aims, one observation. Beneficial use does not tell them apart. -/
theorem beneficial_use_needs_more_than_survival_aim (keepsAlive : Nat → Bool) (f : Nat)
    (beneficial : keepsAlive f = true) :
    Aim.survival ≠ Aim.happiness ∧
      pleasant keepsAlive .survival f = pleasant keepsAlive .happiness f :=
  ⟨fun h => Aim.noConfusion h, beneficial⟩

/-- Let a designer of survival alone pick pleasure with weight `p` out of `q` at each
function, and a good one always. Then `k` pleasures favour goodness, as `q^k` to `p^k`,
whenever pleasure is not the better means. -/
theorem superadded_pleasure_favours_goodness (p q k : Nat) (h : p < q) (hk : 0 < k) :
    p ^ k < q ^ k :=
  Nat.pow_lt_pow_left h (Nat.pos_iff_ne_zero.mp hk)

/-- If pleasure drives behaviour just as well as pain, or better, the survival designer picks
it just as often and the odds do not move. -/
theorem superadded_pleasure_needs_pain_to_serve_as_well :
    ∃ p q : Nat, p = q ∧ ∀ k, p ^ k = q ^ k :=
  ⟨2, 2, rfl, fun _ => rfl⟩

end Goodness

end Paley
