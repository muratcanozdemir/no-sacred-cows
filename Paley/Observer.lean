import Paley.Basic

/-! # The observer's share

E. Sober (2003, 2009) objects to the argument from fine-tuning that we could not
have observed anything else: given that we exist, the constants must be right
whether or not they were designed. J. Weisberg (2005) answers that the selection
effect is only the conditional, *if* we exist the constants are right. Known here
from the Stanford Encyclopedia's *Fine-Tuning*, section 3.2 (second hand). The
argument is later than Paley and concerns physical constants; it applies to any
mark the observer's existence requires.

The cases open to a hypothesis are listed, each as (we exist, the constants are
right). The likelihood of the mark given a condition `c` is `both c / count c`. -/

namespace Paley

abbrev Case := Bool × Bool

/-- How many cases meet `c`. -/
def count (c : Case → Bool) (h : List Case) : Nat := (h.filter c).length
/-- How many meet `c` and have the constants right. -/
def both (c : Case → Bool) (h : List Case) : Nat := count (fun x => c x && x.2) h
/-- No one exists where the constants are wrong. -/
def Livable (h : List Case) : Prop := ∀ x ∈ h, x.1 = true → x.2 = true

/-- Given that we exist, both hypotheses make the mark certain: neither is
favoured, whatever they are. -/
theorem given_existence_no_favour (d c : List Case) (ld : Livable d) (lc : Livable c) :
    both (·.1) d * count (·.1) c = both (·.1) c * count (·.1) d := by
  have certain : ∀ h, Livable h → both (·.1) h = count (·.1) h := by
    intro h l
    unfold both count
    congr 1
    apply List.filter_congr
    intro x hx
    cases e : x.1
    · simp [e]
    · simp [e, l x hx e]
  rw [certain d ld, certain c lc, Nat.mul_comm]

/-- Given only the conditional, nothing is removed: the comparison is the one
made without any selection effect. -/
theorem given_conditional_unchanged (h : List Case) (l : Livable h) :
    count (fun x => !x.1 || x.2) h = h.length ∧
      both (fun x => !x.1 || x.2) h = count (·.2) h := by
  have all : ∀ x ∈ h, (!x.1 || x.2) = true := by
    intro x hx
    cases e : x.1
    · simp
    · simp [l x hx e]
  constructor
  · unfold count
    rw [List.filter_eq_self.mpr all]
  · unfold both count
    congr 1
    apply List.filter_congr
    intro x hx
    simp [all x hx]

end Paley
