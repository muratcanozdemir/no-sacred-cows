import Kant.Basic

/-! The third Section and the concluding remark: freedom, the circle, the two
standpoints and the limit of inquiry. -/

namespace Kant.K3

/-- What may determine a will. -/
inductive Source
  | nature
  | itself
  | chance

/-- §III ¶129-131. A free will is not determined by foreign causes, yet it is not
lawless; so it is a law to itself. -/
theorem a1 {Will : Type} (source : Will → Source) (w : Will) (notNature : source w ≠ .nature)
    (lawful : source w ≠ .chance) : source w = .itself := by
  cases h : source w
  · exact absurd h notNature
  · rfl
  · exact absurd h lawful

/-- That it is not lawless has to be given: a cause without a law is not ruled out
by ruling out foreign causes. -/
theorem a1_needs_law :
    ∃ source : Unit → Source, source () ≠ .nature ∧ source () ≠ .itself :=
  ⟨fun _ => .chance, fun h => Source.noConfusion h, fun h => Source.noConfusion h⟩

/-- §III ¶131-132. To be a law to itself is to act on no maxim that could not be a
universal law. A will can give itself a law that is not universal. -/
theorem a2_refutes_universality :
    ∃ (selfGiven universal : (Bool → Prop) → Prop) (law : Bool → Prop),
      selfGiven law ∧ universal everyone ∧ ¬ universal law :=
  ⟨fun _ => True, fun l => ∀ a, l a, lone true, trivial, fun _ => trivial,
    fun h => Bool.noConfusion (h false)⟩

/-- With that identification, a free will and a will under moral laws are the
same. -/
theorem a2 {Will : Type} (free autonomous moral : Will → Prop) (one : ∀ w, free w ↔ autonomous w)
    (two : ∀ w, autonomous w ↔ moral w) (w : Will) : free w ↔ moral w :=
  (one w).trans (two w)

/-- §III ¶133. A being that can act only under the idea of freedom is bound, in
practice, by the laws that would bind it if it were free. -/
theorem a3 {B : Type} (actsUnderIdea boundAsFree : B → Prop)
    (practical : ∀ b, actsUnderIdea b → boundAsFree b) (all : ∀ b, actsUnderIdea b) (b : B) :
    boundAsFree b := practical b (all b)

/-- That one must think oneself free does not make one so. -/
theorem a3_needs_practical_standpoint :
    ∃ idea free : Unit → Prop, idea () ∧ ¬ free () :=
  ⟨fun _ => True, fun _ => False, trivial, id⟩

/-- §III ¶136-138. Freedom and self-legislation are each the ground of the other and
of nothing else: this gives no reason to hold either. -/
theorem a4 : ∃ free moral : Prop, (free ↔ moral) ∧ ¬ free ∧ ¬ moral :=
  ⟨False, False, Iff.rfl, id, id⟩

/-- §III ¶139-140. What affects me shows only how it affects me. What I am apart
from that is not given in it. -/
theorem a5 {Thing Appearance : Type} (appears : Thing → Appearance) (x y : Thing) (same : appears x = appears y)
    (judge : Appearance → Prop) : judge (appears x) ↔ judge (appears y) := by rw [same]

/-- §III ¶141-142. If all that a being of the sensible world does is prompted from
without, one that finds in itself an activity not so prompted is not only of that
world. -/
theorem a6 {B X : Type} (onlySensible : B → Prop) (does : B → X → Prop) (affected : X → Prop)
    (passive : ∀ b x, onlySensible b → does b x → affected x)
    (me : B) (reason : X) (mine : does me reason) (spontaneous : ¬ affected reason) :
    ¬ onlySensible me :=
  fun s => spontaneous (passive _ _ s mine)

/-- §III ¶143-144. The circle is broken if the standpoint is reached without the
moral law, and membership of it brings freedom and so the law. -/
theorem a7 (member free law : Prop) (reached : member) (brings : member → free) (binds : free → law) :
    law := binds (brings reached)

/-- What reason's spontaneity shows is spontaneity in thinking. It does not of
itself show that anything I do is uncaused from outside. -/
theorem a7_needs_practical :
    ∃ thinks acts : Unit → Prop, thinks () ∧ ¬ acts () :=
  ⟨fun _ => True, fun _ => False, trivial, id⟩

/-- A being: what it would do if it were only intelligence, and what it does. -/
structure Agent (Act : Type) where
  reason : Act
  does : Act → Prop

def Ought {Act : Type} (imperfect : Prop) (g : Agent Act) (a : Act) : Prop := a = g.reason ∧ imperfect

/-- §III ¶145-146. What one would do as a member of the intelligible world alone is
what one ought to do as also a member of the sensible: the intelligible is the
ground, so its law governs. -/
theorem a8 {Act : Type} (g : Agent Act) (governs : Act → Prop) (ground : governs g.reason)
    (imperfect : ¬ ∀ a, g.does a → a = g.reason) : governs g.reason ∧ ∃ a, g.does a ∧ a ≠ g.reason := by
  refine ⟨ground, ?_⟩
  obtain ⟨a, h⟩ := Classical.not_forall.1 imperfect
  exact ⟨a, Classical.not_imp.1 h⟩

/-- That one side of a being grounds the other does not say which should yield. -/
theorem a8_needs_priority :
    ∃ grounds governs : Bool → Prop, grounds true ∧ ¬ governs true :=
  ⟨fun _ => True, fun b => b = false, trivial, fun h => Bool.noConfusion h⟩

/-- §III ¶149-153. The same being may be determined as it appears and not determined
as it is in itself, without contradiction. -/
theorem a9 : ∃ determined : Bool → Unit → Prop, determined true () ∧ ¬ determined false () :=
  ⟨fun side _ => side = true, rfl, Bool.false_ne_true⟩

/-- Taken in one and the same relation, the two cannot both hold. -/
theorem a9_needs_two_relations {T : Type} (determined : T → Prop) (x : T) :
    ¬ (determined x ∧ ¬ determined x) := fun ⟨d, n⟩ => n d

/-- §III ¶155. Reason may think an intelligible world but may not take from it
an object to move the will: what is known of it is only that it is not the world
of sense. -/
theorem a10 {T : Type} (sensible known : T → Prop) (only : ∀ t, known t → sensible t)
    (t : T) (beyond : ¬ sensible t) : ¬ known t := fun k => beyond (only t k)

/-- §III ¶156-157. To explain is to bring under laws whose objects can be
experienced. Freedom cannot be experienced, so it cannot be explained. -/
theorem a11 {T : Type} (explained experienced : T → Prop) (laws : ∀ t, explained t → experienced t)
    (freedom : T) (never : ¬ experienced freedom) : ¬ explained freedom :=
  fun e => never (laws _ e)

/-- §III ¶158-159. Why the law interests us cannot be explained, for the cause would
be pure reason, which is no object of experience. It binds not because it
interests. -/
theorem a12 {C E : Type} (knowable : C → E → Prop) (experienced : C → Prop)
    (fromExperience : ∀ c e, knowable c e → experienced c) (reason : C) (interest : E)
    (pure_ : ¬ experienced reason) : ¬ knowable reason interest :=
  fun k => pure_ (fromExperience _ _ k)

end Kant.K3

namespace Kant.K4

/-- Concluding remark, ¶163. Reason grasps a necessity only from a condition. The
unconditional law has none. So reason does not grasp its necessity. -/
theorem a1 {L C : Type} (grasps : L → Prop) (condition : C → L → Prop)
    (only : ∀ l, grasps l → ∃ c, condition c l) (law : L) (none : ∀ c, ¬ condition c law) :
    ¬ grasps law :=
  fun g => (only _ g).elim fun c h => none c h

end Kant.K4
