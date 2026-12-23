import Hume.Basic

/-! *Treatise* 1.3.11 and 1.3.12 (Gutenberg 4705, lines 4743-5072): the
probability of chances, and the probability of causes.

Hume's account of why a die with four sides of one figure and two of another
produces a belief that the first will turn up: the thought's impulse is split
equally among the sides, reunited on the figure that several sides carry, and the
contrary impulse destroys as much of it as its strength goes. And his maxim that
contrary events betray contrary causes (the watch stopped by a grain of dust). -/

namespace Hume.C

/-- A die: how many sides carry the first figure and how many the second. Each
side takes one unit of the impulse. -/
structure Die where
  one : Nat
  two : Nat

/-- The impulse that falls to a figure: the number of its sides. -/
def Die.impulse (d : Die) (first : Bool) : Nat := if first then d.one else d.two

/-- What is left to the stronger figure after the contrary impulse destroys its
share "as far as its strength goes". -/
def Die.net (d : Die) : Nat := d.one - d.two

/-- Hume's example: four sides and two. Two units of impulse remain on the first
figure out of six: belief "with hesitation and doubt, in proportion to the number of
chances which are contrary". -/
theorem hume_die : (Die.mk 4 2).net = 2 ∧ (Die.mk 4 2).impulse true + (Die.mk 4 2).impulse false = 6 := by
  decide

/-- With equal numbers nothing is left: "perfect indifference". No figure is
believed, whatever the number of sides. -/
theorem equal_sides_no_belief (n : Nat) : (Die.mk n n).net = 0 := by simp [Die.net]

/-- As the contrary sides fall away the belief gains "new degrees of stability":
the net impulse never decreases when a side passes from the second figure to the
first. -/
theorem more_sides_more_belief (a b : Nat) (h : 1 ≤ b) :
    (Die.mk a b).net ≤ (Die.mk (a + 1) (b - 1)).net := by
  simp [Die.net]; omega

/-- Hume's remark that "likely" here says no more than that the superior number of
chances is superior: the preference is fixed by the counts. Two dice with the
same counts give the same belief however they are made. -/
theorem belief_depends_on_counts_only (d e : Die) (h₁ : d.one = e.one) (h₂ : d.two = e.two) :
    d.net = e.net := by
  simp [Die.net, h₁, h₂]

/-! #### The probability of causes: contrary events and hidden causes -/

/-- What can be seen of a watch on a given day: the same spring, the same wheels.
All that is on show is the same each day. -/
abbrev Look := Unit

/-- Whatever record of stoppings there is, a deterministic watch with a hidden
cause produces it: each day's stopping is fixed by whether there was a grain of
dust. The look is the same every day; the grain is not on show. -/
theorem any_record_has_a_hidden_cause (stops : Nat → Bool) :
    ∃ (dust : Nat → Bool) (law : Look → Bool → Bool), ∀ day, stops day = law () (dust day) :=
  ⟨stops, fun _ d => d, fun _ => rfl⟩

/-- So the maxim that "the connexion betwixt all causes and effects is equally
necessary" cannot be refuted by any record of events, however irregular: three
stoppings in four days is as much a record of hidden dust as of a chancy spring. -/
theorem three_in_four_is_fixed_by_dust :
    let dust : Nat → Bool := fun d => decide (d % 4 ≠ 0)
    ((List.range 4).filter fun d => dust d).length = 3 := by
  decide

/-! #### 1.3.12: ten thousand against ten thousand and one -/

/-- What can be felt of a number of experiments: the vivacity is discerned only to the
nearest hundred (a coarse measure, to make the point). -/
def felt (experiments : Nat) : Nat := experiments / 100

/-- Hume: "When the chances on one side amount to ten thousand, and on the other to
ten thousand and one, the judgment gives the preference to the latter, though it is
plainly impossible for the mind to run over every particular view, and distinguish the
superior vivacity". The feelings are the same and the counts differ. So the preference
for the larger number does not come from the feeling; Hume says it comes from "custom
and general rules". -/
theorem preference_outruns_feeling :
    felt 10000 = felt 10001 ∧ 10000 < 10001 := by decide

/-- On any scale of discernment coarser than one, some pair of counts one apart feels
alike. So the feeling cannot be what ranks every pair. -/
theorem some_pair_feels_alike (grain : Nat) (h : 2 ≤ grain) :
    ∃ n, n / grain = (n + 1) / grain :=
  ⟨0, by rw [Nat.zero_div, Nat.zero_add, Nat.div_eq_of_lt (by omega)]⟩

/-! #### Twenty ships -/

/-- In twenty ships nineteen have returned. Transferred to twenty ships now putting
out, nineteen are expected back and one lost: the proportions stay in their first
form. For one ship, the divided images are drawn together and the belief is the
margin: nineteen against one leaves eighteen. -/
theorem twenty_ships : (Die.mk 19 1).net = 18 ∧ 19 + 1 = 20 := by decide

end Hume.C
