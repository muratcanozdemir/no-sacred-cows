import Justification.FormalCause
import Justification.Works
import Justification.Sin
/-! The other direction: Lutheran rejections against Catholic teaching.

Rejections from the Formula of Concord, Epitome I and II (Latin) and Solid
Declaration III and IV (English). The Catholic side is Trent VI (Latin) and the
Catholic paragraphs of the Joint Declaration. -/

namespace Justification.Converse

/-! ### What makes a person righteous -/

open FormalCause

/-- SD III.47 rejects that our formal righteousness is the inherent newness. -/
def NewnessIsFormal (s : State) : Prop := s.part .renewal

/-- SD III.48 rejects that righteousness before God has two parts, forgiveness
and renewal. -/
def TwoParts (s : State) : Prop := s.part .forgiveness ∧ s.part .renewal

theorem trent_under_newness : FallsUnder Trent NewnessIsFormal :=
  ⟨⟨_, trent_holds⟩, fun _ t => (t.only_renewal _).2 rfl⟩

/-- With one formal cause there are not two parts. -/
theorem trent_clear_of_two_parts : ClearOf Trent TwoParts :=
  ⟨⟨_, trent_holds⟩, fun _ t two => Gift.noConfusion ((t.only_renewal _).1 two.1)⟩

theorem declaration_open_on_newness : LeavesOpen Declaration NewnessIsFormal :=
  ⟨⟨trent, ⟨fun _ => trivial⟩, rfl⟩,
   ⟨formula, ⟨formula_holds.all_given⟩, formula_holds.not_renewal⟩⟩

theorem declaration_open_on_two_parts : LeavesOpen Declaration TwoParts :=
  ⟨⟨⟨fun _ => True, fun _ => True⟩, ⟨fun _ => trivial⟩, trivial, trivial⟩,
   ⟨formula, ⟨formula_holds.all_given⟩, fun two => formula_holds.not_renewal two.2⟩⟩

/-! ### What "to justify" means -/

structure Word where
  absolves : Prop
  makes : Prop

/-- Trent chapter 7 and the Annex 2A: forgiveness and being made righteous. -/
def Both (w : Word) : Prop := w.absolves ∧ w.makes

/-- Epitome III.15 rejects that the word is "not the same as to absolve", but
means being made righteous. Read: it means that instead of absolving. -/
def MakesInstead (w : Word) : Prop := ¬ w.absolves ∧ w.makes

/-- Read: it means something other than absolving alone. -/
def MoreThanAbsolves (w : Word) : Prop := w.makes

theorem both_clear_of_instead : ClearOf Both MakesInstead :=
  ⟨⟨⟨True, True⟩, trivial, trivial⟩, fun _ h no => no.1 h.1⟩

theorem both_under_more : FallsUnder Both MoreThanAbsolves :=
  ⟨⟨⟨True, True⟩, trivial, trivial⟩, fun _ h => h.2⟩

/-! ### Love as merit or cause -/

structure Love where
  merits : Prop
  causes : Prop

/-- Trent chapters 7 and 8: nothing before justification merits it, and the
charity infused belongs to its formal cause. -/
def TrentLove (l : Love) : Prop := ¬ l.merits ∧ l.causes

/-- SD III.45: that love or good works are "a merit or cause of
justification". -/
def MeritOrCause (l : Love) : Prop := l.merits ∨ l.causes

theorem trent_under_merit_or_cause : FallsUnder TrentLove MeritOrCause :=
  ⟨⟨⟨False, True⟩, id, trivial⟩, fun _ h => Or.inr h.2⟩

theorem trent_clear_of_merit : ClearOf TrentLove Love.merits :=
  ⟨⟨⟨False, True⟩, id, trivial⟩, fun _ h => h.1⟩

/-- Declaration §25: what precedes or follows faith neither is the basis of
justification nor merits it. Whether love is a cause is not said in these words
about merit. -/
def NoMerit (l : Love) : Prop := ¬ l.merits

theorem declaration_open_on_merit_or_cause : LeavesOpen NoMerit MeritOrCause :=
  ⟨⟨⟨False, True⟩, id, Or.inr trivial⟩,
   ⟨⟨False, False⟩, id, fun h => h.elim id id⟩⟩

/-! ### Who begins conversion -/

structure Start where
  graceBegins : Prop
  cooperates : Prop
  /-- The cooperation comes from the will's own natural powers. -/
  ownPowers : Prop

/-- Chapter 5: the beginning is from prevenient grace, and the will
cooperates. -/
structure TrentStart (s : Start) : Prop where
  grace : s.graceBegins
  cooperates : s.cooperates

/-- Declaration §20: consent is "itself an effect of grace, not ... an action
arising from innate human abilities". -/
structure Consent (s : Start) : Prop extends TrentStart s where
  not_own : ¬ s.ownPowers

/-- Trent with chapter 1, that free will was not extinguished but weakened,
read as saying that the weakened natural power is what cooperates. -/
structure Weakened (s : Start) : Prop extends TrentStart s where
  own : s.ownPowers

/-- Epitome II, third rejection: man begins by his own powers. -/
def BeginsAlone (s : Start) : Prop := s.cooperates ∧ ¬ s.graceBegins

/-- Fourth rejection: grace begins, and then the natural powers help. -/
def NatureHelps (s : Start) : Prop := s.graceBegins ∧ s.cooperates ∧ s.ownPowers

theorem consent_holds : Consent ⟨True, True, False⟩ := ⟨⟨trivial, trivial⟩, id⟩
theorem weakened_holds : Weakened ⟨True, True, True⟩ := ⟨⟨trivial, trivial⟩, trivial⟩

theorem trent_clear_of_begins_alone : ClearOf TrentStart BeginsAlone :=
  ⟨⟨_, consent_holds.toTrentStart⟩, fun _ t no => no.2 t.grace⟩

theorem consent_clear_of_nature : ClearOf Consent NatureHelps :=
  ⟨⟨_, consent_holds⟩, fun _ c no => c.not_own no.2.2⟩

theorem trent_open_on_nature : LeavesOpen TrentStart NatureHelps :=
  ⟨⟨_, weakened_holds.toTrentStart, trivial, trivial, trivial⟩,
   ⟨_, consent_holds.toTrentStart, fun no => no.2.2⟩⟩

theorem weakened_under_nature : FallsUnder Weakened NatureHelps :=
  ⟨⟨_, weakened_holds⟩, fun _ w => ⟨w.grace, w.cooperates, w.own⟩⟩

/-! ### Preserving what was received -/

open Works (Sense)

/-- Declaration §38: works contribute to growth in grace, "so that the
righteousness that comes from God is preserved", not saying in which sense. -/
def Preserved (preserves : Sense → Prop) : Prop := ∃ s, preserves s

/-- Canon 24, "preserved and increased before God", read as acceptance. -/
def BeforeGod (preserves : Sense → Prop) : Prop := preserves .acceptance

/-- SD IV.35 rejects that good works preserve the righteousness of faith. -/
def WorksPreserve (preserves : Sense → Prop) : Prop := preserves .acceptance

theorem declaration_open_on_preserving : LeavesOpen Preserved WorksPreserve :=
  ⟨⟨fun _ => True, ⟨.effects, trivial⟩, trivial⟩,
   ⟨fun s => s = .effects, ⟨.effects, rfl⟩, Sense.noConfusion⟩⟩

theorem before_god_under_preserving : FallsUnder BeforeGod WorksPreserve :=
  ⟨⟨fun _ => True, trivial⟩, fun _ h => h⟩

/-! ### Fulfilling the law and meriting eternal life -/

structure Fulfilment where
  sinless : Prop
  /-- "Satisfied the divine law according to the state of this life." -/
  sufficient : Prop
  merits : Prop

/-- Chapter 16 and canons 23 and 32. -/
structure TrentLaw (f : Fulfilment) : Prop where
  not_sinless : ¬ f.sinless
  sufficient : f.sufficient
  merits : f.merits

/-- Epitome II, fifth rejection: the regenerate can fulfil the law perfectly,
and by it merit eternal life. Its clause "and this is our righteousness" is the
question of the formal cause, above. -/
def PerfectAs (perfect : Fulfilment → Prop) (f : Fulfilment) : Prop :=
  perfect f ∧ f.merits

theorem trentLaw_holds : TrentLaw ⟨False, True, True⟩ := ⟨id, trivial, trivial⟩

theorem trent_clear_if_sinless : ClearOf TrentLaw (PerfectAs Fulfilment.sinless) :=
  ⟨⟨_, trentLaw_holds⟩, fun _ t no => t.not_sinless no.1⟩

theorem trent_under_if_sufficient :
    FallsUnder TrentLaw (PerfectAs Fulfilment.sufficient) :=
  ⟨⟨_, trentLaw_holds⟩, fun _ t => ⟨t.sufficient, t.merits⟩⟩

/-! ### The desire that remains -/

open Sin

/-- Epitome I, second rejection, first part: that depraved desires are not sin.
The Catholic side agrees with the facts in `Sin.Common`. -/
def NotSin (truly : Desire → Prop) (d : Desire) : Prop := ¬ truly d

theorem under_notSin_strict : FallsUnder Common (NotSin strict) :=
  ⟨⟨_, common_holds⟩, fun _ h no => h.unconsented no.2⟩

theorem clear_of_notSin_broad : ClearOf Common (NotSin broad) :=
  ⟨⟨_, common_holds⟩, fun _ h no => no h.contrary⟩

/-- Fix one sense of "sin" for both sides and exactly one of the two
condemnations lands, whichever sense it is. -/
theorem one_sense_one_side (truly : Desire → Prop) (d : Desire) :
    (Canon5 truly d ∨ NotSin truly d) ∧ ¬ (Canon5 truly d ∧ NotSin truly d) :=
  ⟨Classical.em _, fun h => h.2 h.1⟩

end Justification.Converse
