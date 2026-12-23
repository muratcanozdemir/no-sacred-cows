import Hume.Basic

/-! *Treatise* 1.3.2 and 1.3.3 (Gutenberg 4705, lines 2872-3200): the causal
maxim "whatever begins to exist must have a cause", the demonstrations of it that
Hume rejects, and his argument that a cause precedes its effect.

The *Enquiry* takes the maxim for granted (it appears in §11). Each demonstration
is set as a model in which its premises hold and the maxim fails, so that what it
needed is shown. -/

namespace Hume.M

/-! #### The correlative: "every husband must have a wife" -/

/-- People, some married. A husband is a married man; he has a wife. -/
structure Person where
  man : Bool
  married : Bool

def Person.husband (p : Person) : Prop := p.man = true ∧ p.married = true

/-- A thing that begins to exist, and whether something caused it. `effect` is the
relative term: an effect is a thing that has a cause. -/
structure Event where
  cause : Option Nat

def Event.effect (e : Event) : Prop := e.cause.isSome

/-- Every effect has a cause: true of the word. -/
theorem every_effect_has_a_cause (e : Event) (h : e.effect) : ∃ c, e.cause = some c := by
  simpa [Event.effect, Option.isSome_iff_exists] using h

/-- It does not follow that every event is an effect. As not every man is married. -/
theorem not_every_event_is_an_effect : ∃ e : Event, ¬ e.effect :=
  ⟨⟨none⟩, by simp [Event.effect]⟩

theorem not_every_man_is_married : ∃ p : Person, p.man = true ∧ ¬ p.husband :=
  ⟨⟨true, false⟩, rfl, by simp [Person.husband]⟩

/-! #### Clarke and Locke: the uncaused would be self-caused, or caused by nothing -/

/-- Possible sources of an existence: another thing, the thing itself, or nothing. -/
inductive Source (T : Type) | other (t : T) | self | nothing

/-- A thing is uncaused when no source at all is src. The demonstration reads
this as one of the three. -/
def Uncaused {T : Type} (src : T → Option (Source T)) (x : T) : Prop := src x = none

/-- If everything src has a source among these three, and a thing without any is
counted as having one of them, "uncaused" is a contradiction. That is Clarke's and
Locke's step. It is only the premise that there is no further case. -/
theorem clarke_locke {T : Type} (src : T → Option (Source T))
    (everyThingHasASource : ∀ x, src x ≠ none) (x : T) : ¬ Uncaused src x :=
  fun h => everyThingHasASource x h

/-- Hume's reply: excluding all causes excludes the thing itself and nothing as
well. A thing with no source src is not self-caused and not caused by nothing. -/
theorem uncaused_is_none_of_these {T : Type} : ∃ src : T → Option (Source T) ,
    ∀ x, Uncaused src x ∧ src x ≠ some .self ∧ src x ≠ some .nothing :=
  ⟨fun _ => none, fun _ => ⟨rfl, by simp, by simp⟩⟩

/-! #### Hobbes: all times and places are equal -/

/-- A world gives each thing a beginning in time. -/
abbrev Beginnings := Nat → Nat

/-- Hobbes: if nothing fixes when a thing begins, every time is as good as every
other. Shifting every beginning by `k` gives a world that keeps every order and
every gap between beginnings, so that no fact internal to the world picks a time;
yet each of these worlds has beginnings. -/
theorem hobbes_times_are_alike (w : Beginnings) (k : Nat) :
    (∀ a b, w a < w b ↔ w a + k < w b + k) ∧ (0 < k → ∀ a, w a + k ≠ w a) := by
  refine ⟨fun a b => by omega, fun hk a => by omega⟩

/-- And if a reason for the time is demanded, the same demand gives a reason for the
reason's time: "they must stand or fall by the same reasoning". A chain of fixings
that never stops is not complete at any link. -/
theorem fixing_regress (fixes : Nat → Nat → Prop) (noStart : ∀ n, ¬ ∀ m, ¬ fixes m n) :
    ∀ n, ∃ m, fixes m n := by
  intro n
  exact Classical.byContradiction fun h => noStart n (fun m hm => h ⟨m, hm⟩)

/-! #### 1.3.2: priority, and "the annihilation of time" -/

/-- Causes in a chain, each at a time. A cause that exists in full without
producing at once is not the sole cause (Hume's maxim), so in a chain where the
effect is at the cause's first moment, each effect shares its cause's time. -/
theorem cotemporal_chain (time : Nat → Nat) (same : ∀ i, time (i + 1) = time i) :
    ∀ i, time i = time 0 := by
  intro i
  induction i with
  | zero => rfl
  | succ n ih => rw [same, ih]

/-- So there would be no succession in any chain of causes, and all things would
exist at once. Hume's reason for saying a cause precedes its effect. -/
theorem no_succession_if_cotemporal (time : Nat → Nat) (same : ∀ i, time (i + 1) = time i) :
    ∀ i j, time i = time j :=
  fun i j => (cotemporal_chain time same i).trans (cotemporal_chain time same j).symm

/-- The argument needs the maxim for every link. Without it, a chain may have two
causes at one time and a third later: not everything is co-existent. -/
theorem priority_needs_the_maxim :
    ∃ time : Nat → Nat, time 1 = time 0 ∧ time 2 ≠ time 0 :=
  ⟨fun i => if i < 2 then 0 else 1, rfl, by decide⟩

end Hume.M
