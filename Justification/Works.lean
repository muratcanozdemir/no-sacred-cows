import Justification.Basic
/-! Good works after justification: Trent VI, chapter 16 and canons 24 and 32
(from the Latin); Apology IV (English); Solid Declaration IV.35; Joint
Declaration §§25, 38, 39 and its appendix. -/

namespace Justification.Works

/-! ### Canon 24: preservation and increase -/

/-- Two things "righteousness" can mean. -/
inductive Sense | acceptance | effects

structure Growth where
  grows : Sense → Prop
  byWorks : Sense → Prop

/-- What is condemned: that works are not a cause of the increase. -/
def Canon24 (r : Sense) (g : Growth) : Prop := ¬ g.byWorks r

/-- §39 and SD IV.35: acceptance by God is always complete and works do not
preserve it. -/
structure Complete (g : Growth) : Prop where
  no_growth : ¬ g.grows .acceptance
  works_need_growth : ∀ r, g.byWorks r → g.grows r

/-- §39 adds "there can be growth in its effects", without saying by what. -/
structure Declaration (g : Growth) : Prop extends Complete g where
  effects_grow : g.grows .effects

/-- The German Lutheran comment in the appendix: canon 24 "does not apply to us"
if righteousness means what grace effects, which requires that works increase
it. -/
structure Comment (g : Growth) : Prop extends Declaration g where
  by_works : g.byWorks .effects

def fruitsOnly : Growth := ⟨fun r => r = .effects, fun _ => False⟩
def causes : Growth := ⟨fun r => r = .effects, fun r => r = .effects⟩

theorem fruitsOnly_holds : Declaration fruitsOnly :=
  ⟨⟨by simp [fruitsOnly], fun _ h => h.elim⟩, rfl⟩
theorem causes_holds : Comment causes :=
  ⟨⟨⟨by simp [causes], fun _ h => h⟩, rfl⟩, rfl⟩

theorem under_canon24_acceptance : FallsUnder Declaration (Canon24 .acceptance) :=
  ⟨⟨_, fruitsOnly_holds⟩, fun _ h w => h.no_growth (h.works_need_growth _ w)⟩

theorem declaration_open_on_effects : LeavesOpen Declaration (Canon24 .effects) :=
  ⟨⟨fruitsOnly, fruitsOnly_holds, id⟩,
   ⟨causes, causes_holds.toDeclaration, fun no => no rfl⟩⟩

theorem comment_clear_on_effects : ClearOf Comment (Canon24 .effects) :=
  ⟨⟨_, causes_holds⟩, fun _ h no => no h.by_works⟩

/-! ### Canon 32: the merit of eternal life -/

inductive Prize | justification | eternalLife | degrees

structure Merit where
  /-- Given as a promised reward to works. -/
  rewarded : Prize → Prop
  /-- Due to the worth of the works. -/
  worthy : Prize → Prop

/-- Canon 32 with "merit" as §38 glosses it: a reward promised to works. -/
def Canon32Reward (m : Merit) : Prop := ¬ m.rewarded .eternalLife

/-- Canon 32 with "merit" as worth. -/
def Canon32Worth (m : Merit) : Prop := ¬ m.worthy .eternalLife

/-- Apology IV: nothing merits justification (§73); we do not by works merit
eternal life (§75); it is a reward, "due on account of the promise, not on
account of our merits" (§241); works merit degrees of reward (§245).

§75 and §241 are read together: what §75 denies is worth, since §241 grants the
reward. Read §75 as denying a promised reward too and the two clash. -/
structure Apology (m : Merit) : Prop where
  no_justification : ¬ m.rewarded .justification
  unworthy : ¬ m.worthy .eternalLife
  reward : m.rewarded .eternalLife
  degrees : m.rewarded .degrees

/-- Chapter 16 and canon 32 on the reward reading, with §25: eternal life is a
reward to works, justification is not. -/
structure Reward (m : Merit) : Prop where
  no_justification : ¬ m.rewarded .justification
  eternalLife : m.rewarded .eternalLife

def promised : Merit := ⟨fun p => p ≠ .justification, fun _ => False⟩

theorem promised_holds : Apology promised :=
  ⟨by simp [promised], id, by simp [promised], by simp [promised]⟩

theorem apology_clear_of_reward : ClearOf Apology Canon32Reward :=
  ⟨⟨_, promised_holds⟩, fun _ h no => no h.reward⟩

theorem apology_under_worth : FallsUnder Apology Canon32Worth :=
  ⟨⟨_, promised_holds⟩, fun _ h => h.unworthy⟩

/-- "Nothing merits justification" and "the justified merit eternal life" differ
in what is merited, and both fit the Apology on the reward reading. -/
theorem reward_fits_apology : ∃ m, Apology m ∧ Reward m :=
  ⟨promised, promised_holds, promised_holds.no_justification, promised_holds.reward⟩

end Justification.Works
