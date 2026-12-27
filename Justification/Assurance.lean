import Justification.Basic
/-! Assurance of salvation: Trent VI, chapter 9 and canons 13 and 16 (Latin);
Epitome III.6 and Solid Declaration IV.31-34 and VII.69-71 (English); Joint
Declaration §§34-36 (English).

Chapter 9 requires belief that forgiveness is by God's mercy for Christ's sake,
and denies that anyone is forgiven for boasting of certainty, or that the
justified must settle “without any doubt” that they are; “nullus scire valeat
certitudine fidei cui non potest subesse falsum se gratiam Dei esse consecutum”.
Canon 13 condemns that, to obtain forgiveness, everyone must believe “certo et
absque ulla haesitatione propriae infirmitatis et indispositionis” that their sins
are forgiven; canon 16 that anyone should claim “absoluta et infallibili
certitudine” the gift of perseverance to the end, unless by special revelation.

Canons 14 and 15 are not tried here. -/

namespace Justification.Assurance

/-- What a side says of faith and certainty. -/
structure Faith where
  /-- The justified rely on the promise that sins are forgiven for Christ's sake. -/
  trust : Prop
  /-- Faith with doubt arising from one's own weakness still justifies. -/
  weakJustifies : Prop
  /-- Forgiveness is obtained only with certainty free of all such doubt. -/
  doubtFree : Prop
  /-- Faith, once had, can be lost. -/
  lost : Prop
  /-- The believer is infallibly certain of persevering to the end. -/
  sureOfEnd : Prop
  law : weakJustifies → ¬ doubtFree

/-- Canon 13. -/
def Canon13 (f : Faith) : Prop := f.doubtFree
/-- Canon 16, without a special revelation. -/
def Canon16 (f : Faith) : Prop := f.sureOfEnd

/-- Solid Declaration VII.69-71: whoever believes, “with a strong or with a weak
faith, has eternal life”; Epitome III.6: believers must not doubt that for Christ's
sake they have a gracious God; SD IV.31-33: faith does not remain in those who lose
the Holy Spirit. -/
structure Formula (f : Faith) : Prop where
  trust : f.trust
  weak : f.weakJustifies
  lost : f.lost

/-- Declaration §36: the believer “may be concerned about his salvation when he
looks upon his own weaknesses”, and “may yet be certain that God intends his
salvation”. We read the concern as doubt arising from his own weakness; that is a
premise of ours. -/
structure Declaration (f : Faith) : Prop where
  trust : f.trust
  weak : f.weakJustifies

def lutheran : Faith where
  trust := True
  weakJustifies := True
  doubtFree := False
  lost := True
  sureOfEnd := False
  law := fun _ h => h

def lutheranSure : Faith := { lutheran with sureOfEnd := True }

theorem lutheran_holds : Formula lutheran := ⟨trivial, trivial, trivial⟩
theorem lutheranSure_holds : Formula lutheranSure := ⟨trivial, trivial, trivial⟩
theorem lutheran_declares : Declaration lutheran := ⟨trivial, trivial⟩
theorem lutheranSure_declares : Declaration lutheranSure := ⟨trivial, trivial⟩

theorem formula_clear_of_canon13 : ClearOf Formula Canon13 :=
  ⟨⟨_, lutheran_holds⟩, fun f h => f.law h.weak⟩

theorem declaration_clear_of_canon13 : ClearOf Declaration Canon13 :=
  ⟨⟨_, lutheran_declares⟩, fun f h => f.law h.weak⟩

theorem formula_open_on_canon16 : LeavesOpen Formula Canon16 :=
  ⟨⟨lutheranSure, lutheranSure_holds, trivial⟩, ⟨lutheran, lutheran_holds, fun h => h⟩⟩

theorem declaration_open_on_canon16 : LeavesOpen Declaration Canon16 :=
  ⟨⟨lutheranSure, lutheranSure_declares, trivial⟩, ⟨lutheran, lutheran_declares, fun h => h⟩⟩

/-! ### Chapter 9 against Epitome III.6 on certainty of one's own grace

Trent: no one can know, “with the certainty of faith, to which nothing false can
attach”, that he has obtained grace. Epitome III.6: believers must hold it certain
that they have a gracious God. These exclude each other only if “certain” is the
same in both, which is an identification, and so a premise. -/

structure Certainty where
  /-- Own grace can be known with the certainty of faith. -/
  knowable : Prop
  /-- Believers must hold their own grace certain. -/
  mustHold : Prop
  /-- Ought implies can. -/
  ought_can : mustHold → knowable

def TrentIX (c : Certainty) : Prop := ¬ c.knowable
def EpitomeIII6 (c : Certainty) : Prop := c.mustHold

theorem certainty_clash : Exclude TrentIX EpitomeIII6 :=
  fun c t m => t (c.ought_can m)

/-- The two certainties told apart: the certainty of faith, to which nothing false
can attach, and the certainty Epitome III.6 asks believers to have. -/
structure TwoSenses where
  knowableOfFaith : Prop
  knowableSo : Prop
  mustHold : Prop
  /-- Ought implies can, in the sense of what ought to be held. -/
  ought_can : mustHold → knowableSo

/-- With two senses, Trent's denial and the Epitome's demand can both be true. So
the clash needs the premise that the sense is one. -/
theorem certainty_clash_needs_same_sense :
    ∃ c : TwoSenses, ¬ c.knowableOfFaith ∧ c.mustHold :=
  ⟨⟨False, True, True, id⟩, id, trivial⟩

end Justification.Assurance
