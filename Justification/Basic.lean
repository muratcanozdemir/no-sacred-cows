/-! When a condemnation touches a doctrine.

A doctrine is the set of situations in which its statements hold, and a canon is
the sentence it condemns. A doctrine falls under the canon if it commits its
holder to that sentence, is clear of it if it commits them to the denial, and
otherwise leaves it open. The first two require that the doctrine can be held at
all, so that neither holds vacuously. -/

namespace Justification
variable {M : Type}

/-- The doctrine is consistent and entails what the canon condemns. -/
structure FallsUnder (D C : M → Prop) : Prop where
  consistent : ∃ m, D m
  entails : ∀ m, D m → C m

/-- The doctrine is consistent and entails the denial of what is condemned. -/
structure ClearOf (D C : M → Prop) : Prop where
  consistent : ∃ m, D m
  denies : ∀ m, D m → ¬ C m

/-- The doctrine can be held with the condemned sentence and without it. -/
structure LeavesOpen (D C : M → Prop) : Prop where
  with_it : ∃ m, D m ∧ C m
  without_it : ∃ m, D m ∧ ¬ C m

/-- Two bodies of statements that cannot both be true. -/
def Exclude (D₁ D₂ : M → Prop) : Prop := ∀ m, D₁ m → ¬ D₂ m

end Justification
