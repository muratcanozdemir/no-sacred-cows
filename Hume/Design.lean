import Hume.Dialogues
import Hume.Treatise

/-! *Dialogues* Parts III to V (Gutenberg 4583, lines 900-1477).

Three arguments, as models: the voice in the clouds (an effect whose own features
settle its cause, against a world whose order does not); Philo's regress of
designers ("why not stop at the material world?"); and the counterpoising weight,
which shows that one mass and an aggregate are not told apart by their effect. -/

namespace Hume.Des

/-! #### The voice in the clouds and the order of the world -/

/-- What each hypothesis makes of a datum, from experience: an articulate message
(sense, many languages, instruction) has been seen made by minds, never by wind. -/
def likMind : Nat := 5
def likWind : Nat := 0

/-- For the voice, the likelihoods differ, and the weight goes to a mind, whatever
the (equal, positive) priors. This is Cleanthes's case, and it needs no experience of
the origin of voices of this size: the features of the effect decide. -/
theorem voice_favours_mind (p : Nat) (hp : 0 < p) :
    Hume.D.weightMind p likWind < Hume.D.weightMind p likMind :=
  Hume.D.likelihood_breaks_tie p likMind likWind hp (by decide)

/-- The world's order is the same case only if its likelihoods are the same as the
voice's. Philo's reply is that for the world they are not known: if they are equal,
the datum moves nothing. -/
theorem world_moves_nothing_if_equal (pm px l : Nat) (hl : 0 < l) :
    Hume.D.weightMind pm l ≤ Hume.D.weightMind px l ↔ pm ≤ px :=
  Hume.D.equal_likelihood_moves_nothing pm px l hl

/-! #### The regress of designers -/

/-- Each level of order needs a cause: the world's order a mind, that mind's order
another mind, and so on. If some level is held without a further cause, everything
below it is accounted for. (`Hume.T.Grounded`) -/
theorem stop_at_mind_or_matter (m : Nat) (stop : Nat → Prop) (h : stop m) :
    ∀ d k, k + d = m → Hume.T.Grounded stop k :=
  Hume.T.stop_grounds_below stop m h

/-- Where it stops, one thing is left unexplained, whichever it is. Stopping at the
world leaves the world's order brute; stopping at a mind leaves that mind's order
brute. The count of brute facts is one in each. So the step to a mind buys one more
explained thing and costs the same number of brute ones. This is Philo's "why go so
far?"; Cleanthes's reply is that explanation by what is more general is still gain. -/
theorem brute_facts_equal (m n : Nat) :
    (List.range (m + 1)).count m = (List.range (n + 1)).count n := by
  have h : ∀ x, (List.range (x + 1)).count x = 1 := by
    intro x
    rw [List.range_succ, List.count_append]
    have : x ∉ List.range x := by simp
    simp [List.count_eq_zero.2 this]
  rw [h m, h n]

/-! #### The counterpoising weight -/

/-- A weight raised in one scale is balanced by powers in the other. Several bodies
that sum to the same power give the same effect as one. -/
theorem partition_not_told_apart (parts : List Nat) :
    ∃ one : List Nat, one.length = 1 ∧ one.sum = parts.sum :=
  ⟨[parts.sum], rfl, by simp⟩

/-- If the power needed exceeds the greatest ever found in a single body, a single
body is excluded by experience; an aggregate of smaller bodies is not (from two up).
"The former supposition becomes still more probable and natural." -/
theorem aggregate_if_beyond_single (bodies : List Nat) (need : Nat)
    (beyond : ∀ b ∈ bodies, b < need) (two : 2 ≤ need) :
    (∀ b ∈ bodies, b ≠ need) ∧ ∃ parts : List Nat, parts.length = 2 ∧ parts.sum = need ∧
      ∀ p ∈ parts, p < need :=
  ⟨fun b hb => Nat.ne_of_lt (beyond b hb), [1, need - 1], rfl, by simp; omega,
    fun p hp => by simp at hp; omega⟩

end Hume.Des
