import Hume.Basic

/-! Sections VII and VIII: necessary connexion, liberty and necessity. -/

namespace Hume.H7

/-- §7 ¶49. An idea of power must be traced to an impression. -/
theorem a1 {P : Type} (idea impression : P → Prop) (copy : Copy idea impression)
    (power : P) (have_ : idea power) : impression power :=
  copy power have_

/-- §7 ¶50. Were a power seen in a single instance, its effect could be foreseen
without experience. It cannot be, so none is seen. -/
theorem a2 {Object : Type} (seesPower foreseesFirst : Object → Prop)
    (power_shows : ∀ x, seesPower x → foreseesFirst x)
    (noForesight : ∀ x, ¬ foreseesFirst x) : ∀ x, ¬ seesPower x :=
  fun x h => noForesight x (power_shows x h)

theorem a2_needs_foresight :
    ∃ seesPower foreseesFirst : Unit → Prop, seesPower () ∧ ¬ foreseesFirst () :=
  ⟨fun _ => True, fun _ => False, trivial, id⟩

/-- §7 ¶52. Were we conscious of the power of the will, we should know how far it
reaches and why it stops. We learn that only by trying. -/
theorem a3 (conscious knowsLimits : Prop) (power_shows : conscious → knowsLimits)
    (byTrial : ¬ knowsLimits) : ¬ conscious :=
  fun h => byTrial (power_shows h)

/-- A state of a man: whether the limb is sound, and whether he wills to move it. He
is aware of the willing, and the limb moves only if both hold. -/
structure Arm where
  sound : Bool
  willed : Bool

/-- What he is aware of from within. -/
def Arm.within (a : Arm) : Bool := a.willed

/-- Whether the limb moves. -/
def Arm.moves (a : Arm) : Bool := a.sound && a.willed

/-- ¶52, the man "suddenly struck with a palsy in the leg or arm": from within the
two states are the same, and the limb moves in one and not in the other. So being
conscious of willing does not tell how far the will reaches. -/
theorem a3_needs_transparency :
    ∃ x y : Arm, x.within = y.within ∧ x.moves ≠ y.moves :=
  ⟨⟨true, true⟩, ⟨false, true⟩, rfl, by decide⟩

/-- Nor does any amount of such awareness: whatever he has willed in the past, a
sound limb and a palsied one look the same from within. -/
theorem a3_awareness_never_enough (n : Nat) :
    ∃ x y : Arm, (List.replicate n x).map Arm.within = (List.replicate n y).map Arm.within ∧
      x.moves ≠ y.moves :=
  ⟨⟨true, true⟩, ⟨false, true⟩, by simp [Arm.within], by decide⟩

/-- §7 ¶53. The same argument for the will's command of its own ideas. -/
theorem a4 {Faculty : Type} (conscious knows : Faculty → Prop)
    (power_shows : ∀ f, conscious f → knows f) (overIdeas : Faculty)
    (ignorant : ¬ knows overIdeas) : ¬ conscious overIdeas :=
  fun h => ignorant (power_shows _ h)

/-- A mind: how much it can hold before ideas disperse, and how many it tries to
call up. In health the first is large, in a disorder small. -/
structure Mind where
  capacity : Nat
  tries : Nat

/-- What it is aware of from within, and how many ideas it has before it. -/
def Mind.within (m : Mind) : Nat := m.tries
def Mind.has (m : Mind) : Nat := min m.tries m.capacity

/-- ¶53: "the empire of the will over our mind is more intelligible"? No: its extent
is learned by trial, "much greater in health than in sickness". Same effort, same
awareness, different result. -/
theorem a4_needs_transparency :
    ∃ x y : Mind, x.within = y.within ∧ x.has ≠ y.has :=
  ⟨⟨5, 5⟩, ⟨2, 5⟩, rfl, by decide⟩

/-- §7 ¶57. The theory holds that the Deity has power, and we no more know how.
So the rule "not knowing how, deny the power" cannot be one it relies on. -/
theorem a5 {Agent : Type} (knownHow hasPower : Agent → Prop) (god : Agent)
    (theism : hasPower god) (unknown : ¬ knownHow god) :
    ¬ ∀ a, ¬ knownHow a → ¬ hasPower a :=
  fun rule => rule god unknown theism

/-- §7 ¶58. If every source of the idea has been searched and none gives an
impression, there is no idea. -/
theorem a6 {Source : Type} (gives : Source → Prop) (idea : Prop)
    (copy : idea → ∃ s, gives s) (searched : ∀ s, ¬ gives s) : ¬ idea :=
  fun h => let ⟨s, hs⟩ := copy h; searched s hs

/-- §7 ¶59. Instances exactly alike show no quality that one of them does not. -/
theorem a7 {Q : Type} (shows : Nat → Q → Prop) (alike : ∀ i q, shows i q ↔ shows 0 q)
    (q : Q) : (∃ i, shows i q) ↔ shows 0 q :=
  ⟨fun ⟨i, h⟩ => (alike i q).1 h, fun h => ⟨0, h⟩⟩

/-! #### §7 ¶60: the two definitions

`cause i` and `effect i` say what happens on occasion `i`. -/

/-- The first: every like object is followed by a like one. -/
def Constant (cause effect : Nat → Bool) : Prop := ∀ i, cause i = true → effect i = true

/-- The second: the appearance conveys the thought, as it does in a mind that has
seen the pair `n` times running and no exception. -/
def Expected (cause effect : Nat → Bool) (n : Nat) : Prop :=
  0 < n ∧ ∀ i, i < n → cause i = true ∧ effect i = true

/-- Neither definition gives the other: a regularity no one has seen, and a habit
formed on a run that later breaks. -/
theorem a8_refutes_equivalence :
    (∃ c e, Constant c e ∧ ¬ Expected c e 0) ∧ (∃ c e, Expected c e 1 ∧ ¬ Constant c e) := by
  refine ⟨⟨fun _ => true, fun _ => true, fun _ h => h, fun h => by simp [Expected] at h⟩,
    ⟨fun _ => true, fun i => decide (i < 1), ⟨by decide, fun i hi => ⟨rfl, by simp [hi]⟩⟩,
      fun h => by have := h 1 rfl; simp at this⟩⟩

/-- They agree for a mind that has seen every occasion, when the cause occurs on
each. It is no one's mind. -/
theorem a8_ideal (c e : Nat → Bool) (occurs : ∀ i, c i = true) :
    Constant c e ↔ ∀ n, 0 < n → Expected c e n :=
  ⟨fun h _ hn => ⟨hn, fun i _ => ⟨occurs i, h i (occurs i)⟩⟩,
    fun h i _ => ((h (i + 1) (Nat.succ_pos i)).2 i (Nat.lt_succ_self i)).2⟩

/-- §7 ¶60, "or in other words where, if the first object had not been, the
second never had existed". Constant conjunction does not give that: here the
effect always follows, and would have come anyway. `did` says what happens if
the cause is, or is not, produced. -/
theorem a9_not_counterfactual :
    ∃ did : Bool → Bool, (did true = true) ∧ ¬ (did false = false) :=
  ⟨fun _ => true, rfl, by decide⟩

end Hume.H7

namespace Hume.H8

/-- §8 ¶64. Were every object wholly new, no kind would be met twice, and there
would be no conjunction to observe. -/
theorem a1 {Kind : Type} (kindOf : Nat → Kind) (allNew : ∀ i j, kindOf i = kindOf j → i = j)
    (i j : Nat) (later : i < j) : kindOf i ≠ kindOf j :=
  fun h => Nat.ne_of_lt later (allNew i j h)

/-- §8 ¶67-68. "A contrariety of effects always betrays a contrariety of causes."
For any record of motives and acts there are hidden circumstances that make the
act a function of motive and circumstance. So no record could refute it. -/
theorem a2_needs_more_than_record {Motive Act : Type} (motive : Nat → Motive)
    (act : Nat → Act) :
    ∃ (hidden : Nat → Nat) (law : Motive → Nat → Act), ∀ i, act i = law (motive i) (hidden i) :=
  ⟨id, fun _ i => act i, fun _ => rfl⟩

/-- §8 ¶73. "If we choose to move, we also may." This can hold of someone who
could not have chosen otherwise. -/
theorem a3_needs_only_this_liberty :
    ∃ (acts : Bool → Bool) (canChoose : Bool → Prop),
      (∀ choice, acts choice = choice) ∧ canChoose false ∧ ¬ canChoose true :=
  ⟨id, fun c => c = false, fun _ => rfl, rfl, by decide⟩

/-- §8 ¶74. If whatever is caused is necessitated, and nothing is uncaused, then
nothing is un-necessitated: liberty so meant is chance. -/
theorem a4 {Event : Type} (caused necessary : Event → Prop) (def_ : ∀ e, caused e → necessary e)
    (noChance : ∀ e, caused e) : ∀ e, necessary e :=
  fun e => def_ e (noChance e)

/-- A cause that only inclines is neither: `outcomes` are the acts it leaves
open. -/
theorem a4_needs_definition :
    ∃ outcomes : List Bool, outcomes ≠ [] ∧ ¬ ∃ a, outcomes = [a] :=
  ⟨[true, false], by simp, by simp⟩

/-- §8 ¶76. "Deny necessity, and consequently causes", and the person is as
untainted after the crime as at birth. An act can depend on character without
being fixed by it: the kind man may do either, the cruel man only harm. -/
theorem a5_refutes_dilemma :
    ∃ may : Bool → Bool → Prop, may true true ∧ may true false ∧ may false true ∧
      ¬ may false false ∧ (∃ act, may true act ∧ ¬ may false act) :=
  ⟨fun kind act => kind = true ∨ act = true, Or.inl rfl, Or.inl rfl, Or.inr rfl, by simp,
    false, Or.inl rfl, by simp⟩

/-- What the argument does need: if acts do not depend on character at all, they
are no evidence of it. -/
theorem a5_dependence_suffices {Character Act : Type} (may : Character → Act → Prop)
    (independent : ∀ c d a, may c a ↔ may d a) (c d : Character) :
    ¬ ∃ a, may c a ∧ ¬ may d a :=
  fun ⟨a, h, h'⟩ => h' ((independent c d a).1 h)

/-- §8 ¶79-80. If blame answers only to what is near at hand, whoever is resented
is still resented once one believes all is for the best. -/
theorem a6 {Near Whole Feeling : Type} (blame : Near → Whole → Feeling)
    (natural : ∀ n w w', blame n w = blame n w') (resentment : Feeling → Prop)
    (n : Near) (best plain : Whole) (h : resentment (blame n plain)) :
    resentment (blame n best) :=
  natural n plain best ▸ h

theorem a6_needs_nearness :
    ∃ blame : Unit → Bool → Bool, blame () false ≠ blame () true :=
  ⟨fun _ w => w, Bool.false_ne_true⟩

/-- §8 ¶78, ¶81. The second horn. If guilt passes back along necessary causes,
it reaches the first. Hume leaves this unanswered. -/
theorem a7 (guilty : Nat → Prop) (back : ∀ n, guilty (n + 1) → guilty n) (n : Nat)
    (act : guilty n) : guilty 0 := by
  induction n with
  | zero => exact act
  | succ n ih => exact ih (back n act)

end Hume.H8
