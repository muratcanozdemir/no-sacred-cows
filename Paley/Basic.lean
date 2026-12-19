/-! William Paley, *Natural Theology* (1802), chapters I to III.

`F x`: `x` shows contrivance, "relation to an end". `M y x`: `y` made `x`.
`I y`: `y` is intelligent. -/

namespace Paley
variable {α : Type} (F I : α → Prop) (M : α → α → Prop)

/-- "There cannot be design without a designer; contrivance without a
contriver." -/
def NeedsContriver : Prop := ∀ x, F x → ∃ y, I y ∧ M y x

/-- **Chapter III.** The eye shows contrivance, so it had a contriver. Valid
from the premise; the watch plays no part in the inference. -/
theorem eye_has_contriver (n : NeedsContriver F I M) (eye : α) (h : F eye) :
    ∃ y, I y ∧ M y eye := n eye h

/-- What the watch shows without the premise: that some contrivances have
contrivers does not give it to the rest. -/
theorem analogy_needs_premise :
    ∃ (F I : Bool → Prop) (M : Bool → Bool → Prop),
      (F true ∧ ∃ y, I y ∧ M y true) ∧ F false ∧ ¬ NeedsContriver F I M := by
  refine ⟨fun _ => True, fun y => y = true, fun _ x => x = true,
    ⟨trivial, true, rfl, rfl⟩, trivial, fun n => ?_⟩
  obtain ⟨_, _, h⟩ := n false trivial
  exact Bool.noConfusion h

/-! ### Chapter II: the watch that makes watches -/

/-- A contriver is not another watch: "the first watch was no cause at all to
the second" in the sense of author. -/
def ContriverIntelligent (author : α → α → Prop) : Prop :=
  ∀ x, F x → ∃ y, I y ∧ author y x

/-- "A chain composed of an infinite number of links can no more support
itself." Each watch made by the one before, none intelligent: the premise that
each had a maker is met and no contriver appears. -/
theorem regress_needs_authorship :
    ∃ (F I : Nat → Prop) (M : Nat → Nat → Prop),
      (∀ x, F x) ∧ (∀ x, ∃ y, M y x) ∧ (∀ x, ¬ I x) ∧ ¬ NeedsContriver F I M := by
  refine ⟨fun _ => True, fun _ => False, fun y x => y = x + 1, fun _ => trivial,
    fun x => ⟨x + 1, rfl⟩, fun _ h => h, fun n => ?_⟩
  obtain ⟨_, h, _⟩ := n 0 trivial
  exact h

/-- With the premise, the length of the series makes no difference: there is a
contriver for each watch, finite series or infinite. -/
theorem length_makes_no_difference (n : NeedsContriver F I M) (chain : Nat → α)
    (w : ∀ k, F (chain k)) (k : Nat) : ∃ y, I y ∧ M y (chain k) := n _ (w k)

/-! ### Who contrived the contriver -/

/-- What can contrive is itself contrived: fit for an end. -/
def MindIsContrivance : Prop := ∀ y, I y → F y

/-- No endless ascent of contrivers. -/
def AscentEnds : Prop := WellFounded fun y x => I y ∧ M y x

/-- Paley's premise turned on the designer: with a designer that is itself
fitted to an end, there is no first, and nothing shows contrivance. -/
theorem designer_regress (n : NeedsContriver F I M) (m : MindIsContrivance F I)
    (ends : AscentEnds I M) : ∀ x, ¬ F x := by
  intro x
  induction ends.apply x with
  | intro x _ ih =>
    intro h
    obtain ⟨y, iy, my⟩ := n x h
    exact ih y ⟨iy, my⟩ (m y iy)

/-- The way out: a contriver that shows no contrivance. Both premises then hold
of an eye. -/
theorem unmade_designer :
    ∃ (F I : Bool → Prop) (M : Bool → Bool → Prop),
      F true ∧ NeedsContriver F I M ∧ ¬ MindIsContrivance F I ∧ AscentEnds I M := by
  refine ⟨fun x => x = true, fun y => y = false, fun y x => y = false ∧ x = true, rfl,
    fun x h => ⟨false, rfl, rfl, h⟩, fun m => Bool.noConfusion (m false rfl), ?_⟩
  refine ⟨fun x => ⟨x, fun y hy => ⟨y, fun z hz => ?_⟩⟩⟩
  obtain ⟨_, _, h⟩ := hy
  obtain ⟨_, _, hz⟩ := hz
  subst_vars
  exact Bool.noConfusion hz

/-! ### One author -/

/-- A contriver for each contrivance is not one for all. -/
theorem one_contriver_not_given :
    ∃ (F I : Bool × Bool → Prop) (M : Bool × Bool → Bool × Bool → Prop),
      NeedsContriver F I M ∧ (∃ x, F x) ∧ ¬ ∃ y, ∀ x, F x → M y x := by
  refine ⟨fun x => x.2 = false, fun y => y.2 = true,
    fun y x => y.1 = x.1 ∧ y.2 = true ∧ x.2 = false,
    fun x h => ⟨(x.1, true), rfl, rfl, rfl, h⟩, ⟨(true, false), rfl⟩, fun ⟨y, h⟩ => ?_⟩
  exact Bool.noConfusion ((h (true, false) rfl).1.symm.trans (h (false, false) rfl).1)

/-! ### Likelihoods (Sober's reconstruction) -/

/-- Of `100` cases for each hypothesis, `ld` of the designed and `lc` of the
undesigned show the mark; `pd` and `pc` are the prior weights. -/
def FavoursDesign (ld lc : Nat) : Prop := lc < ld
def DesignMoreProbable (ld lc pd pc : Nat) : Prop := lc * pc < ld * pd

theorem equal_priors (ld lc p : Nat) (h : FavoursDesign ld lc) (hp : 0 < p) :
    DesignMoreProbable ld lc p p := Nat.mul_lt_mul_of_pos_right h hp

/-- The watch can favour design however strongly and design stay the less
probable. -/
theorem likelihood_needs_priors :
    FavoursDesign 90 1 ∧ ¬ DesignMoreProbable 90 1 1 1000 := by
  simp [FavoursDesign, DesignMoreProbable]

/-! ### A third answer -/

/-- Keep a variant when it does better, else keep what there was. No step looks
further than the variant in hand. -/
def select (score : Nat → Nat) (now variant : Nat) : Nat :=
  if score now < score variant then variant else now

def run (score : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => select score (run score n) (run score n + 1)

/-- Where each small change toward the end is a gain, selection reaches any
degree of fit, with no contriver of the result. -/
theorem selection_reaches (score : Nat → Nat) (gain : ∀ k, score k < score (k + 1))
    (n : Nat) : run score n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, select, ih, gain n]

/-- Where a step down lies between, it does not: the whole of Paley's case rests
on there being no such path. -/
theorem selection_needs_path :
    ∃ score : Nat → Nat, score 0 < score 2 ∧ ∀ n, run score n = 0 := by
  refine ⟨fun k => if k = 2 then 9 else if k = 0 then 1 else 0, by decide, fun n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => simp [run, select, ih]

end Paley
