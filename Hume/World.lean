import Hume.Basic
import Hume.Dialogues

/-! *Treatise* 1.4.2 (Gutenberg 4705, lines 7093-7223): the coherence argument for
the continued existence of body, and why it cannot be a custom.

The porter and the letter: a sound as of a door, and no door seen to move. Unless
the door exists unperceived and was moved, the perceptions contradict past
experience. And Hume's objection to its being a plain inference from custom: a
habit is acquired only from perceptions, so it cannot reach "a greater degree of
regularity in some objects which are not perceived". -/

namespace Hume.W

/-- A moment of the world: whether a door sound occurs, and whether the door moves
(whether or not anyone sees it). -/
structure Moment where
  sound : Bool
  moved : Bool

/-- What is perceived of a moment: the sound, and whether the motion was seen
(the motion is seen only if one is looking). -/
structure Percept where
  sound : Bool
  seen : Bool

/-- A world: the moments, and at each whether someone is looking. -/
structure World where
  moments : List Moment
  looking : List Bool

/-- What a mind has of a world: the percepts. -/
def World.percepts (w : World) : List Percept :=
  (w.moments.zip w.looking).map fun p => ⟨p.1.sound, p.1.moved && p.2⟩

/-- The regularity found in experience: a sound goes with a motion. -/
def Law (m : Moment) : Prop := m.sound = true → m.moved = true

/-- Of what is perceived alone, the regularity is broken: a sound with no motion
seen. -/
def PerceivedLaw (p : Percept) : Prop := p.sound = true → p.seen = true

/-- The porter case: a sound while no one looks. -/
def porter : World := ⟨[⟨true, true⟩], [false]⟩

/-- The perceptions break the law as perceived... -/
theorem perceived_law_broken : ¬ ∀ p ∈ porter.percepts, PerceivedLaw p := by
  simp [porter, World.percepts, PerceivedLaw]

/-- ...but the law holds of the world, because the door did move. This is "the only
supposition upon which I can reconcile these contradictions". -/
theorem world_law_holds : ∀ m ∈ porter.moments, Law m := by
  simp [porter, Law]

/-- The perceptions do not choose between this world and one where the law fails:
a sound, no motion, no one looking. Both give the very same percepts. -/
theorem perceptions_cannot_choose :
    let rival : World := ⟨[⟨true, false⟩], [false]⟩
    rival.percepts = porter.percepts ∧ ¬ ∀ m ∈ rival.moments, Law m := by
  simp [porter, World.percepts, Law]

/-! #### A habit reaches no further than what is perceived -/

/-- What custom has to go on: how often a sound was perceived with a motion seen. -/
def habit (ps : List Percept) : Nat := (ps.filter fun p => p.sound && p.seen).length

/-- A habit, which is a function of the percepts, cannot tell the two worlds apart:
it is the same in both. So custom cannot be what carries us to the door that was
not perceived. Something else must (Hume: the imagination, "like a galley put in
motion by the oars"). -/
theorem habit_blind_to_unperceived :
    let rival : World := ⟨[⟨true, false⟩], [false]⟩
    habit rival.percepts = habit porter.percepts := by
  decide

/-- The extension of the law to unperceived moments is a premise: nothing in the
percepts fixes it. -/
theorem extension_is_a_premise :
    ∃ w v : World, w.percepts = v.percepts ∧ (∀ m ∈ w.moments, Law m) ∧ ¬ ∀ m ∈ v.moments, Law m :=
  ⟨porter, ⟨[⟨true, false⟩], [false]⟩, by simp [porter, World.percepts], world_law_holds,
    by simp [Law]⟩

/-! #### The principle of individuation (T 1.4.2, lines 7269-7328)

Identity is "the invariableness and uninterruptedness of any object, through a
supposed variation of time". A succession of related objects "is considered with the
same smooth and uninterrupted progress of the imagination" and so is taken for one.
The relation of resemblance, step by step, is not transitive. -/

/-- A succession of states in which each step changes one feature. Each consecutive
pair is alike in three places of four. -/
def drift : List (List Bool) :=
  [[true, true, true, true], [true, true, true, false], [true, true, false, false],
   [true, false, false, false], [false, false, false, false]]

/-- Smooth step by step. -/
theorem drift_is_smooth :
    ∀ i, i < 4 → 3 ≤ Hume.D.sim (drift.getD i []) (drift.getD (i + 1) []) := by decide

/-- But the ends are not alike at all. Taken as one object because every step is
smooth, the succession ends in something that shares nothing with where it began:
the relation by which we judge identity is not transitive. -/
theorem ends_unlike : Hume.D.sim (drift.getD 0 []) (drift.getD 4 []) = 0 := by decide

/-! #### The double existence (T 1.4.2, lines 7643-7802) -/

/-- The imagination says resembling perceptions are the same and continued; reflection
says perceptions are interrupted and different. With one kind of thing, the two
cannot both hold of it. -/
theorem one_sort_contradiction {X : Type} (x : X) (interrupted continued : X → Prop)
    (reflection : ∀ y, interrupted y) (imagination : ∀ y, continued y)
    (exclusive : ∀ y, ¬ (interrupted y ∧ continued y)) : False :=
  exclusive x ⟨reflection x, imagination x⟩

/-- With two kinds, perceptions that are interrupted and objects that continue, both
demands are met: "ascribing these contrary qualities to different existences". -/
theorem two_sorts_no_contradiction :
    ∃ (interrupted continued : Bool → Prop),
      (∀ y, y = false → interrupted y) ∧ (∀ y, y = true → continued y) ∧
      ∀ y, ¬ (interrupted y ∧ continued y) :=
  ⟨fun y => y = false, fun y => y = true, fun _ h => h, fun _ h => h, fun y h => by
    cases y <;> simp_all⟩

end Hume.W
