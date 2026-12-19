import Leibniz.Basic

/-! §9: no two beings perfectly alike. `R a b` is how `b` stands to `a`, and
nothing else is true of the monads. -/

namespace Leibniz

/-- A relabelling of the monads that leaves every relation as it was. -/
structure Symmetry {M D : Type} (R : M → M → D) where
  to : M → M
  back : M → M
  back_to : ∀ a, back (to a) = a
  to_back : ∀ a, to (back a) = a
  keeps : ∀ a b, R (to a) (to b) = R a b

/-- Nothing that can be said without naming them tells `i` from `j`. -/
def Alike {M D : Type} (R : M → M → D) (i j : M) : Prop :=
  ∃ s : Symmetry R, s.to i = j

/-- §9 holds just when the universe has no symmetry. -/
theorem identity_of_indiscernibles_iff {M D : Type} (R : M → M → D) :
    (∀ i j, Alike R i j → i = j) ↔ ∀ s : Symmetry R, ∀ i, s.to i = i := by
  constructor
  · exact fun h s i => (h i (s.to i) ⟨s, rfl⟩).symm
  · intro h i j ⟨s, hs⟩
    rw [← hs, h s i]

/-- Each monad can stand in a relation to every other, so mirror all of them,
and there still be two alike (Max Black's two spheres). §9 does not follow from
§56. -/
theorem mirroring_allows_twins :
    ∃ i j : Bool, i ≠ j ∧ Alike (fun a b : Bool => a == b) i j :=
  ⟨true, false, by decide,
    ⟨⟨not, not, by decide, by decide, by decide⟩, rfl⟩⟩

/-- A universe that begins symmetrical stays so under a law that treats like
alike: change from within (§11) never tells the twins apart. -/
theorem symmetry_persists {W : Type} (law swap : W → W)
    (even : ∀ w, law (swap w) = swap (law w)) (w : W) (h : swap w = w) (n : Nat) :
    swap (iter law n w) = iter law n w := by
  induction n generalizing w with
  | zero => exact h
  | succ n ih => exact ih (law w) (by rw [← even, h])

end Leibniz
