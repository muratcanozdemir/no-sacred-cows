import Hume.Dialogues

/-! *Dialogues* Part XI (Gutenberg 4583, lines 2917-2923): "There may four
hypotheses be framed concerning the first causes of the universe: that they are
endowed with perfect goodness; that they have perfect malice; that they are opposite,
and have both goodness and malice; that they have neither goodness nor malice. Mixed
phenomena can never prove the two former unmixed principles; and the uniformity and
steadiness of general laws seem to oppose the third. The fourth, therefore, seems by
far the most probable."

A world is a pattern of good and evil and a kind of law. What each hypothesis can
produce is stated; the weights follow. -/

namespace Hume.H

/-- The kinds of world in question: good only, evil only, a mixture under uniform
laws, a mixture under laws that give way (a combat). -/
inductive Kind | allGood | allEvil | mixedUniform | mixedCombat
  deriving DecidableEq

inductive Hyp | goodness | malice | opposite | neither
  deriving DecidableEq

/-- What each can produce. The unmixed can make only their own; the opposite
principles, being at odds, show it in the laws (Philo's claim, named below as a
premise); the indifferent source has no preference among them. -/
def produces : Hyp → Kind → Prop
  | .goodness, k => k = .allGood
  | .malice, k => k = .allEvil
  | .opposite, k => k = .mixedCombat
  | .neither, _ => True

instance (h : Hyp) (k : Kind) : Decidable (produces h k) := by
  cases h <;> simp [produces] <;> infer_instance

/-- Likelihood of the observed kind on each: one if it is produced. (The
indifferent source has four kinds to choose from, so each is a quarter, and the
others are scaled likewise; here only whether the likelihood is positive matters
for the ranking, and the indifferent has the one positive entry.) -/
def lik (h : Hyp) (k : Kind) : Nat := if produces h k then 1 else 0

/-- What we see: good and evil mixed, under laws steady and uniform. -/
def seen : Kind := .mixedUniform

/-- Mixed phenomena give the two unmixed hypotheses nothing. -/
theorem unmixed_excluded : lik .goodness seen = 0 ∧ lik .malice seen = 0 := by decide

/-- Given Philo's premise, that opposed principles would show as a combat and not as
uniform laws, the third is excluded too. Only the fourth has weight, whatever the
(equal) priors. -/
theorem only_indifference_has_weight (prior : Nat) :
    Hume.D.weightMind prior (lik .goodness seen) = 0 ∧
    Hume.D.weightMind prior (lik .malice seen) = 0 ∧
    Hume.D.weightMind prior (lik .opposite seen) = 0 ∧
    Hume.D.weightMind prior (lik .neither seen) = prior := by
  simp [Hume.D.weightMind, lik, produces, seen]

/-- The premise is doing it. If opposed principles could give uniform laws (a
treaty, say), the third hypothesis has the same weight as the fourth, and the
phenomena do not choose between them. -/
theorem third_needs_the_combat_premise :
    let produces' : Hyp → Kind → Prop := fun h k =>
      produces h k ∨ (h = .opposite ∧ k = .mixedUniform)
    produces' .opposite seen ∧ produces' .neither seen := by
  decide

end Hume.H
