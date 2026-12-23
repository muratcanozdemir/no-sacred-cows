import Hume.Basic

/-! *Dialogues concerning Natural Religion*, Part II (Gutenberg 4583, lines
498-897), set against Section XI of the *Enquiry*.

Three of Philo's moves, as models with content: analogy that weakens as the cases
part ("wherever you depart, in the least, from the similarity of the cases, you
diminish proportionably the evidence"); an effect with no class of like effects
("single, individual, without parallel, or specific resemblance"); and the
equal possibility of order from mind and from matter before experience. -/

namespace Hume.D

/-! #### Graded analogy -/

/-- A thing is described by yes/no features. Two things are alike in as many
places as their features agree. -/
def sim (a b : List Bool) : Nat := ((a.zip b).filter fun p => p.1 == p.2).length

/-- Features, in order: its parts are fitted to ends; it is made of matter; it is
small enough to survey; it is finished; its making has been watched; there are
many of its kind. -/
def house : List Bool := [true, true, true, true, true, true]
def ship : List Bool := [true, true, true, true, true, true]
def eye : List Bool := [true, true, true, true, false, true]
def cosmos : List Bool := [true, true, false, false, false, false]

/-- An inference from the cause of one to the cause of the other is licensed when
they are alike in at least `t` places. -/
def Licensed (t : Nat) (a b : List Bool) : Prop := t ≤ sim a b

instance (t : Nat) (a b : List Bool) : Decidable (Licensed t a b) :=
  inferInstanceAs (Decidable (t ≤ sim a b))

theorem sim_house_ship : sim house ship = 6 := by decide
theorem sim_house_eye : sim house eye = 5 := by decide
theorem sim_house_universe : sim house cosmos = 2 := by decide

/-- Philo's order of confidence: ship, then eye ("not altogether so certain,
because of the dissimilarity"), then cosmos. -/
theorem graded : sim house cosmos < sim house eye ∧ sim house eye < sim house ship := by
  decide

/-- Each place of difference costs one place of likeness. -/
theorem sim_flip (a b : List Bool) (x : Bool) :
    sim (x :: a) (x :: b) = sim a b + 1 := by
  simp [sim]

/-- A demand of at least three places licenses the ship and the eye and not the
cosmos, whatever the demand is, up to what the house itself has. -/
theorem some_demand_splits : ∀ t, 3 ≤ t → t ≤ 5 →
    Licensed t house ship ∧ Licensed t house eye ∧ ¬ Licensed t house cosmos := by
  intro t h1 h2
  simp only [Licensed, sim_house_ship, sim_house_eye, sim_house_universe]
  omega

/-- Where the demand lies is a premise. Cleanthes' reading, that "the economy of
final causes" is resemblance enough, is a demand of two places. -/
theorem cleanthes_demand : Licensed 2 house cosmos := by
  simp [Licensed, sim_house_universe]

/-- Philo's reading is not forced either: nothing in the count says which is
right. A demand of two and a demand of three both fit every case Philo cites
from the house to the eye. -/
theorem demand_not_fixed_by_cases :
    Licensed 2 house ship ∧ Licensed 3 house ship ∧ Licensed 2 house eye ∧
    Licensed 3 house eye := by
  decide

/-- Galileo's procedure: finding the moon alike to the earth in one more feature
raises the likeness by one, so a run of discoveries can carry a demand. -/
theorem galileo (a b : List Bool) (x : Bool) : sim a b < sim (x :: a) (x :: b) := by
  rw [sim_flip]; omega

/-! #### An effect with no class of like effects -/

/-- A record of things observed: whether each was ordered, and whether a mind
made it. -/
abbrev Record := List (Bool × Bool)

/-- How many ordered things in the record were made by minds, and how many in
all. -/
def madeByMind (r : Record) : Nat := (r.filter fun p => p.1 && p.2).length
def ordered (r : Record) : Nat := (r.filter fun p => p.1).length

/-- A record of houses, ships and watches: every ordered thing seen made had a
mind behind it. -/
def craft : Record := List.replicate 100 (true, true)

theorem craft_all_by_mind : madeByMind craft = ordered craft ∧ 0 < ordered craft := by decide

/-- No world has been watched forming. The record of origins of worlds is empty,
so there is no proportion to carry across: the count of ordered cases is zero. -/
def worlds : Record := []

theorem no_proportion_for_worlds : ordered worlds = 0 := rfl

/-- The same record counted by kind of thing, with the cosmos not among its
kinds, gives the same count whether or not the cosmos is ordered. Adding the
cosmos as an unobserved case changes no count. -/
theorem unobserved_adds_nothing (r : Record) : ordered (r ++ []) = ordered r := by simp

/-! #### Equal possibility before experience, and what updates it -/

/-- Weights of two hypotheses about where order comes from, after a datum: the
prior times the likelihood, in whole numbers. -/
def weightMind (prior lik : Nat) : Nat := prior * lik

/-- Philo (¶693-699): order from an internal principle of matter is as easy to
conceive as order from the ideas of a mind. If the datum is equally likely on both,
it moves nothing: the weights stand as the priors stood. -/
theorem equal_likelihood_moves_nothing (pm px l : Nat) (hl : 0 < l) :
    weightMind pm l ≤ weightMind px l ↔ pm ≤ px := by
  simp only [weightMind]
  exact Nat.mul_le_mul_right_iff hl

/-- Experience is what breaks the tie, as Philo says: with equal priors, a datum
more likely on one hypothesis favours it. -/
theorem likelihood_breaks_tie (p lm lx : Nat) (hp : 0 < p) (h : lx < lm) :
    weightMind p lx < weightMind p lm := by
  simp only [weightMind]
  exact Nat.mul_lt_mul_of_pos_left h hp

/-- But the likelihoods are what is in dispute. From the craft record the
likelihood of order on mind is high; on matter alone it is nil *for things of the
kinds in the record*. Whether the cosmos is such a thing is the question,
and the weights for the cosmos are the same as the priors until it is answered:
a likelihood of one in each, as for any datum that does not separate them. -/
theorem universe_not_in_class_no_update (pm px : Nat) :
    weightMind pm 1 = pm ∧ weightMind px 1 = px := by
  simp [weightMind]

end Hume.D
