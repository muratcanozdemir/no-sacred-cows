import Aquinas.Basic

/-! # *De ente et essentia*, chapter 4: the existence of what is not its own being

Latin: Aquinas, *De ente et essentia*, c. 4 (corpusthomisticum.org, read in
chapters 4 and the passage on intelligences). The argument:

"Omnis autem essentia vel quiditas potest intelligi sine hoc quod aliquid
intelligatur de esse suo; possum enim intelligere quid est homo vel Phoenix et
tamen ignorare an esse habeat in rerum natura. Ergo patet quod esse est aliud ab
essentia vel quiditate, nisi forte sit aliqua res, cuius quiditas sit ipsum suum
esse."

"Non autem potest esse quod ipsum esse sit causatum ab ipsa forma vel quiditate rei
(dico sicut a causa efficiente) quia sic aliqua res esset sui ipsius causa ... Ergo
oportet quod omnis talis res ... habeat esse ab alio. Et quia omne, quod est per
aliud, reducitur ad illud quod est per se sicut ad causam primam, oportet quod sit
aliqua res, quae sit causa essendi omnibus rebus, eo quod ipsa est esse tantum." -/

namespace Aquinas

section Real
variable {α : Type} (Part Grasped : α → Prop)

/-- Whatever belongs to what a thing is, is grasped in grasping what it is:
"nulla essentia sine his, quae sunt partes essentiae, intelligi potest". -/
def Transparent : Prop := ∀ x, Part x → Grasped x

/-- If grasping the essence leaves out that the thing exists, existence is no
part of the essence. -/
theorem existence_not_part (t : Transparent Part Grasped) (x : α)
    (ng : ¬ Grasped x) : ¬ Part x :=
  fun p => ng (t x p)

/-- Without transparency the argument fails: something may belong to what a thing
is and still not be seen on grasping it, as that water is hydrogen and oxygen. -/
theorem real_distinction_needs_transparency :
    ∃ (Part Grasped : Unit → Prop), (∀ x, ¬ Grasped x) ∧ ∃ x, Part x :=
  ⟨fun _ => True, fun _ => False, fun _ h => h, (), trivial⟩

end Real

section Cause
variable {α : Type} (c : α → α → Prop) (Distinct : α → Prop)

/-- Everything whose existence is not its essence has a cause of its existence. -/
def DistinctIsCaused : Prop := ∀ x, Distinct x → ∃ y, c y x

/-- From the chain of causes of being to the one that is "esse tantum": whatever
is derived from a first, the first has no cause, so no distinct existence. -/
theorem first_is_pure_being (d : DistinctIsCaused c Distinct) (x : α)
    (h : Derived c x) : ∃ y, ¬ Distinct y := by
  obtain ⟨y, hy⟩ := arrive_at_first c x h
  exact ⟨y, fun dy => hy (d y dy)⟩

/-- The dichotomy "from the principles of its nature or from outside" leaves out
what is simply there. A thing whose existence differs from its essence, caused by
nothing. -/
theorem brute_existence_needs_cause :
    ∃ (c : Unit → Unit → Prop) (Distinct : Unit → Prop),
      Distinct () ∧ ¬ DistinctIsCaused c Distinct :=
  ⟨fun _ _ => False, fun _ => True, trivial, fun h => by
    obtain ⟨_, hy⟩ := h () trivial
    exact hy⟩

/-- "Dico sicut a causa efficiente": the essence cannot produce its own existence,
for the thing would precede itself. But an essence may ground its existence
without producing it, which is what is said of God. Without the restriction to
efficient causes the premise that the cause is another has no force. -/
theorem formal_ground_needs_efficient_only :
    ∃ (c Grounds : Unit → Unit → Prop),
      (∀ x, ¬ c x x) ∧ Grounds () () ∧ ¬ ∃ y, c y () :=
  ⟨fun _ _ => False, fun _ _ => True, fun _ h => h, trivial, fun ⟨_, h⟩ => h⟩

end Cause

section Unique
variable {α : Type} (Pure : α → Prop) (Via : α → α → Prop)

/-- "Impossibile est ut fiat plurificatio alicuius nisi per additionem differentiae,
vel per hoc quod forma recipitur in diversis materiis, vel per hoc quod unum est
absolutum et aliud receptum": the ways in which two things share a nature. -/
def OnlyThreeWays (Differs : α → α → Prop) : Prop :=
  ∀ x y, x ≠ y → Differs x y

/-- Pure being cannot differ by a difference, nor by matter, nor by reception,
since any of these makes it not pure. -/
def PureIsPlain (Differs : α → α → Prop) : Prop :=
  ∀ x y, Pure x → Pure y → ¬ Differs x y

theorem pure_being_unique (Differs : α → α → Prop) (o : OnlyThreeWays Differs)
    (p : PureIsPlain Pure Differs) (x y : α) (hx : Pure x) (hy : Pure y) : x = y :=
  Classical.byContradiction fun ne => p x y hx hy (o x y ne)

/-- Without "only three ways", two things that are pure being and differ in
nothing but being two: a bare numerical difference. -/
theorem uniqueness_needs_only_three_ways :
    ∃ (Pure : Bool → Prop) (Differs : Bool → Bool → Prop),
      PureIsPlain Pure Differs ∧ (∀ x, Pure x) ∧ ∃ x y : Bool, x ≠ y :=
  ⟨fun _ => True, fun _ _ => False, fun _ _ _ _ h => h, fun _ => trivial, true, false, by decide⟩

end Unique

end Aquinas
