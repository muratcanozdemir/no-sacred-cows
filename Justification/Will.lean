import Justification.Basic
/-! The will before conversion: Trent VI, chapters 5 and 6 and canons 4 and 9
(from the Latin); Solid Declaration II and III (English); Joint Declaration §21.

The Lutheran sentences of §21 (no cooperating, no contributing, grace can be
rejected, "mere passive", yet "fully involved personally") are read as saying
what the Formula says, so one bundle serves for both. -/

namespace Justification.Will

structure State where
  /-- Faith alone receives justification. -/
  faithAlone : Prop
  /-- There must be a movement in the person's will. -/
  movement : Prop
  /-- The will must itself contribute that movement. -/
  contribution : Prop
  cooperates : Prop
  canRefuse : Prop
  /-- "Like something lifeless" does nothing at all. -/
  lifeless : Prop
  passive : Prop

/-- SD II.7: no cooperation. II.59 and 89: not like a stone, "purely passive".
II.60: grace can be resisted. II.70: there must be movement in the will, which
II.71 ascribes to God alone. III.31: faith is the only means. -/
structure Formula (s : State) : Prop where
  faithAlone : s.faithAlone
  movement : s.movement
  no_contribution : ¬ s.contribution
  no_cooperation : ¬ s.cooperates
  canRefuse : s.canRefuse
  alive : ¬ s.lifeless
  passive : s.passive

/-- Chapter 5: the will, moved by grace, assents and cooperates, and could
refuse. -/
structure Trent (s : State) : Prop where
  movement : s.movement
  contribution : s.contribution
  cooperates : s.cooperates
  canRefuse : s.canRefuse
  alive : ¬ s.lifeless

/-- Canon 9, "faith alone" in the sense that no movement in the will is needed. -/
def Canon9Movement (s : State) : Prop := s.faithAlone ∧ ¬ s.movement

/-- Canon 9 in the sense that the will need contribute nothing. -/
def Canon9Contribution (s : State) : Prop := s.faithAlone ∧ ¬ s.contribution

/-- Canon 4 as one description: does not cooperate, and cannot refuse, and is
lifeless and merely passive. -/
def Canon4Whole (s : State) : Prop :=
  ¬ s.cooperates ∧ ¬ s.canRefuse ∧ s.lifeless ∧ s.passive

/-- Canon 4 clause by clause: any one of them is condemned. -/
def Canon4Each (s : State) : Prop :=
  ¬ s.cooperates ∨ ¬ s.canRefuse ∨ s.lifeless ∨ s.passive

def formula : State := ⟨True, True, False, False, True, False, True⟩
def trent : State := ⟨False, True, True, True, True, False, False⟩

theorem formula_holds : Formula formula :=
  ⟨trivial, trivial, id, id, trivial, id, trivial⟩
theorem trent_holds : Trent trent := ⟨trivial, trivial, trivial, trivial, id⟩

theorem trent_excludes_formula : Exclude Trent Formula :=
  fun _ t f => f.no_cooperation t.cooperates

theorem clear_of_canon9_movement : ClearOf Formula Canon9Movement :=
  ⟨⟨_, formula_holds⟩, fun _ h c => c.2 h.movement⟩

theorem under_canon9_contribution : FallsUnder Formula Canon9Contribution :=
  ⟨⟨_, formula_holds⟩, fun _ h => ⟨h.faithAlone, h.no_contribution⟩⟩

theorem clear_of_canon4_whole : ClearOf Formula Canon4Whole :=
  ⟨⟨_, formula_holds⟩, fun _ h c => c.2.1 h.canRefuse⟩

theorem under_canon4_each : FallsUnder Formula Canon4Each :=
  ⟨⟨_, formula_holds⟩, fun _ h => Or.inl h.no_cooperation⟩

end Justification.Will
