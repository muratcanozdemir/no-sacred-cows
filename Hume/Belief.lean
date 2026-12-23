import Hume.Basic

/-! *Treatise* 1.3.7 and 1.3.8 (Gutenberg 4705, lines 3605-4024): what belief is
and what produces it.

Two arguments: belief is not a matter of what is conceived, since the reader of a
romance and the reader of a history conceive the same; and belief needs both a
present impression and a custom, shown by three experiments. -/

namespace Hume.B

/-- A mind: what it conceives (as a list of ideas) and how lively the conception. -/
structure Mind where
  content : List Nat
  vivacity : Nat

/-- Belief is a lively conception: vivacity at least `t`. -/
def Mind.believes (t : Nat) (m : Mind) : Prop := t ≤ m.vivacity

/-- Hume's argument (l.3635-3670): the believer and the doubter conceive the same.
So no way of saying what belief is that looks only at what is conceived can be
right, for the two minds agree in everything such a way looks at. -/
theorem belief_not_content (t : Nat) (hpos : 0 < t) :
    ¬ ∃ B : List Nat → Prop, ∀ m : Mind, m.believes t ↔ B m.content := by
  intro ⟨B, h⟩
  have a := (h ⟨[1, 2], t⟩).1 (Nat.le_refl t)
  have b := (h ⟨[1, 2], 0⟩).2 a
  simp [Mind.believes] at b
  omega

/-- A source of liveliness: a present impression, a custom of its being followed
by the idea, and the impression's own liveliness. -/
structure Occasion where
  present : Bool
  customCount : Nat
  impression : Nat

/-- The idea gets the impression's liveliness only if both an impression is
present and custom has formed. -/
def Occasion.lent (o : Occasion) : Nat :=
  if o.present = true ∧ 1 ≤ o.customCount then o.impression else 0

/-- The three experiments. A first impression with no past conjunction gives no
belief; a custom with the impression turned into an idea gives none; with both,
the idea is as lively as the impression. -/
theorem experiments :
    (⟨true, 0, 9⟩ : Occasion).lent = 0 ∧ (⟨false, 50, 9⟩ : Occasion).lent = 0 ∧
      (⟨true, 50, 9⟩ : Occasion).lent = 9 := by decide

/-- Neither alone does it, whatever the amounts: belief needs both. -/
theorem needs_both (o : Occasion) (h : 0 < o.impression) :
    0 < o.lent ↔ o.present = true ∧ 1 ≤ o.customCount := by
  unfold Occasion.lent
  by_cases c : o.present = true ∧ 1 ≤ o.customCount <;> simp [c, h]

/-! #### 1.3.9: other relations, credulity, and education

Resemblance and contiguity enliven an idea a little when alone and more with
custom; testimony is "an image as well as an effect", so it gets the resemblance
bonus on top of what experience of witnesses supports (credulity); and education,
the repetition of a mere idea with no impression, produces belief "individually the
same" as vividness. The last sits badly with the third experiment of 1.3.8. -/

/-- Liveliness of an idea: what is lent by impression and custom, plus a bonus for
resemblance or contiguity, plus the force of its own repetition. -/
def liveliness (o : Occasion) (bonus repeats : Nat) : Nat := o.lent + bonus + repeats

/-- Credulity: of two testimonies equally supported by custom, the one that resembles
what it reports is the more believed. -/
theorem resemblance_makes_credulous (o : Occasion) (b : Nat) (hb : 0 < b) :
    liveliness o 0 0 < liveliness o b 0 := by
  simp [liveliness]; omega

/-- Education breaks the "needs both" result of 1.3.8. Take no present impression
and a long repetition of the idea: the liveliness reaches any threshold, and by
Hume's definition that is belief. So either belief by education is not belief, or
the third experiment's conclusion holds of belief from experience only. -/
theorem education_gives_belief_without_impression (t : Nat) :
    ∃ o : Occasion, o.present = false ∧ t ≤ liveliness o 0 t :=
  ⟨⟨false, 0, 0⟩, rfl, by simp [liveliness, Occasion.lent]⟩

/-- 1.3.10: the poet's idea may be more vivid than the historian's and is not
believed ("the mere phantom of belief"); madness gives every chimera the vivacity of
an impression. So belief cannot be vivacity above a threshold alone: there is a
difference of feeling besides degree, which Hume says "reflection and general rules"
mark. With degrees alone, no threshold sorts the poet from the historian. -/
theorem poetry_breaks_a_threshold :
    ¬ ∃ t : Nat, (t ≤ 9 ↔ False) ∧ (t ≤ 5 ↔ True) := by
  intro ⟨t, h₁, h₂⟩
  have a := h₂.2 trivial
  have b : ¬ t ≤ 9 := fun h => h₁.1 h
  omega

/-- 1.3.12: voluntary repetition does not do it. "A person who would voluntarily
repeat any idea in his mind, though supported by one past experience, would be no more
inclined to believe the existence of its object, than if he had contented himself with
one survey of it": each act is separate and joins not its force with the rest. Only
undesigned repetition over a long time pools. -/
def pooled (designed : Bool) (repeats : Nat) : Nat := if designed then 0 else repeats

theorem voluntary_repetition_pools_nothing (n : Nat) : pooled true n = 0 := rfl

/-- And that is what lets education (undesigned, long) differ from a liar's effort
(designed, short): same number of repetitions, different effect. -/
theorem same_repeats_different_effect :
    ∃ n, pooled true n < pooled false n := ⟨1, by decide⟩

/-! #### 1.3.5: memory and imagination differ only in vivacity -/

/-- A perception: what is conceived, how lively, and whether there was an original
impression of it (a fact that is not present to the mind). -/
structure Perception where
  content : List Nat
  vivacity : Nat
  hadOriginal : Bool

/-- What the mind has to go on: the content and the liveliness. "It is impossible to
recal the past impressions, in order to compare them with our present ideas." -/
def Perception.within (p : Perception) : List Nat × Nat := (p.content, p.vivacity)

/-- Two perceptions alike from within, one a memory and one a fiction: the liar who
has repeated his lie until he remembers it. -/
theorem memory_not_checkable :
    ∃ m f : Perception, m.within = f.within ∧ m.hadOriginal = true ∧ f.hadOriginal = false :=
  ⟨⟨[1, 2], 7, true⟩, ⟨[1, 2], 7, false⟩, rfl, rfl, rfl⟩

/-- A memory fades: its liveliness falls as time passes, to zero. So an old memory
and a faint fancy come to the same liveliness, and "we are at a loss to determine
whether any image proceeds from the fancy or the memory". -/
def faded (v age : Nat) : Nat := v - age

theorem old_memory_meets_faint_fancy :
    ∃ v age fancy : Nat, faded v age = fancy ∧ 0 < fancy ∧ 0 < age :=
  ⟨9, 4, 5, rfl, by decide, by decide⟩

end Hume.B
