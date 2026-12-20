import Justification.Basic
/-! What makes a person righteous before God: Trent VI, chapter 7 and canons 10
and 11 (from the Latin); Formula of Concord, Solid Declaration III (English);
Joint Declaration §§22 to 23. -/

namespace Justification.FormalCause

inductive Gift | imputation | forgiveness | renewal

structure State where
  /-- Is given to the justified. -/
  given : Gift → Prop
  /-- Belongs to that by which they are righteous before God. -/
  part : Gift → Prop

/-- Trent, chapter 7: "the one formal cause is the justice of God ... by which
he makes us just", inherent in us. -/
structure Trent (s : State) : Prop where
  only_renewal : ∀ g, s.part g ↔ g = .renewal
  forgiven : s.given .forgiveness
  renewed : s.given .renewal

/-- Solid Declaration III. §§14 and 39: our righteousness is Christ's obedience
imputed, and forgiveness. §§47 and 48: not the inherent newness, and not two
parts, forgiveness and renewal. §41: faith is never alone. -/
structure Formula (s : State) : Prop where
  imputed : s.part .imputation
  forgiveness : s.part .forgiveness
  not_renewal : ¬ s.part .renewal
  all_given : ∀ g, s.given g

/-- Joint Declaration §§22 and 23: forgiveness and renewal "are not to be
separated", and Christ's righteousness is ours. -/
structure Declaration (s : State) : Prop where
  all_given : ∀ g, s.given g

/-- A reading of §23, "justification remains ... not dependent on the
life-renewing effects of grace": renewal is no part of righteousness. -/
def Independent (s : State) : Prop := Declaration s ∧ ¬ s.part .renewal

/-- Canon 10's second clause: that we are formally just by Christ's own justice. -/
def Canon10 (s : State) : Prop := s.part .imputation

/-- Canon 11, "to the exclusion of the grace and charity ... inherent in them",
read as exclusion from what makes righteous. The canon's last clause, that "the
grace by which we are justified" is only God's favour, points this way. -/
def Canon11Part (s : State) : Prop := ¬ s.part .renewal

/-- Canon 11 read as denying that the gift is given at all. -/
def Canon11Gift (s : State) : Prop := ¬ s.given .renewal

def trent : State := ⟨fun _ => True, fun g => g = .renewal⟩
def formula : State := ⟨fun _ => True, fun g => g ≠ .renewal⟩

theorem trent_holds : Trent trent := ⟨fun _ => Iff.rfl, trivial, trivial⟩
theorem formula_holds : Formula formula :=
  ⟨by simp [formula], by simp [formula], by simp [formula], fun _ => trivial⟩

theorem trent_excludes_formula : Exclude Trent Formula :=
  fun _ t f => f.not_renewal ((t.only_renewal _).2 rfl)

theorem formula_under_canon10 : FallsUnder Formula Canon10 :=
  ⟨⟨_, formula_holds⟩, fun _ h => h.imputed⟩

theorem formula_under_canon11_part : FallsUnder Formula Canon11Part :=
  ⟨⟨_, formula_holds⟩, fun _ h => h.not_renewal⟩

theorem formula_clear_of_canon11_gift : ClearOf Formula Canon11Gift :=
  ⟨⟨_, formula_holds⟩, fun _ h no => no (h.all_given _)⟩

/-- "Inseparable" does not say whether renewal is part of righteousness. -/
theorem declaration_open_on_canon11 : LeavesOpen Declaration Canon11Part :=
  ⟨⟨formula, ⟨formula_holds.all_given⟩, formula_holds.not_renewal⟩,
   ⟨trent, ⟨fun _ => trivial⟩, fun no => no rfl⟩⟩

theorem declaration_open_on_canon10 : LeavesOpen Declaration Canon10 :=
  ⟨⟨formula, ⟨formula_holds.all_given⟩, formula_holds.imputed⟩,
   ⟨trent, ⟨fun _ => trivial⟩, by simp [Canon10, trent]⟩⟩

/-- So the Declaration can be held with Trent's account and with the Formula's,
though the two cannot be held together. -/
theorem declaration_fits_either :
    (∃ s, Declaration s ∧ Trent s) ∧ (∃ s, Declaration s ∧ Formula s) :=
  ⟨⟨trent, ⟨fun _ => trivial⟩, trent_holds⟩,
   ⟨formula, ⟨formula_holds.all_given⟩, formula_holds⟩⟩

/-- On the stronger reading of §23 it falls under canon 11. -/
theorem independent_under_canon11 : FallsUnder Independent Canon11Part :=
  ⟨⟨formula, ⟨formula_holds.all_given⟩, formula_holds.not_renewal⟩, fun _ h => h.2⟩

end Justification.FormalCause
