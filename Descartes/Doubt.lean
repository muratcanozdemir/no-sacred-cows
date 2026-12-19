import Descartes.Basic

/-! The first Meditation: what may be doubted. -/

namespace Descartes.D1

/-- ¶1-2. A belief that is not held outright, and each of whose grounds has lost
a premise, falls. -/
theorem a1 {P : Type} (rules : List (List P × P)) (base : P → Prop) (q : P)
    (bare : ¬ base q) (cut : ∀ ps, (ps, q) ∈ rules → ∃ p ∈ ps, ¬ Got rules base p) :
    ¬ Got rules base q := by
  intro h
  cases h with
  | base g => exact bare g
  | step mem all => exact (cut _ mem).elim fun p ⟨hp, no⟩ => no (all p hp)

/-- Removing one foundation does not bring down what also rests on another. -/
theorem a1_needs_only_support :
    ∃ (rules : List (List (Fin 3) × Fin 3)) (base : Fin 3 → Prop),
      ([0], 2) ∈ rules ∧ ¬ Got rules base 0 ∧ Got rules base 2 := by
  refine ⟨[([0], 2), ([1], 2)], fun p => p = 1, by decide, fun h => ?_,
    Got.step (ps := [1]) (by decide) fun p hp => Got.base (List.mem_singleton.1 hp)⟩
  cases h with
  | base g => exact absurd g (by decide)
  | step mem _ => simp at mem

/-- ¶3. Where the cases in which the senses err look from inside like the cases
in which they do not, they are not to be trusted in either. -/
theorem a2 {Case Look : Type} (look : Case → Look) (right : Case → Prop) (bad good : Case)
    (alike : look bad = look good) (erred : ¬ right bad) : ¬ Certain look right good :=
  fun h => erred (h bad alike)

/-- "It deceived me once" is not enough. A sense that errs only about what is far
off, where one can tell that it is far off, is certain about what is near. -/
theorem a2_refutes_once :
    ∃ (look : Bool → Bool) (right : Bool → Prop), (∃ c, ¬ right c) ∧ Certain look right true :=
  ⟨id, fun far => far = true, ⟨false, Bool.false_ne_true⟩, fun _ h => h⟩

/-- ¶4-5. If a dream can be just like this, and in it I have no hands, then I am
not certain that I have hands. -/
theorem a3 {W E : Type} (seen : W → E) (hands : W → Prop) (now dream : W)
    (noMark : seen dream = seen now) (handless : ¬ hands dream) : ¬ Certain seen hands now :=
  fun h => handless (h dream noMark)

/-- ¶6-7. If every part of an image is copied from something real, and there is an
image with a part, then something is real. -/
theorem a4 {Image Part Thing : Type} (partOf : Part → Image → Prop) (copies : Part → Thing → Prop)
    (copied : ∀ p i, partOf p i → ∃ t, copies p t) (some_ : ∃ p i, partOf p i) : ∃ _t : Thing, True :=
  some_.elim fun p ⟨i, h⟩ => (copied p i h).elim fun t _ => ⟨t, trivial⟩

/-- That images are built of simpler parts does not say the parts were copied
from anything. A dreamer's images can be composed where no part is a copy. -/
theorem a4_needs_copying :
    ∃ (partOf copies : Bool → Bool → Prop), (∃ p i, partOf p i) ∧ ¬ ∃ p t, copies p t :=
  ⟨fun _ _ => True, fun _ _ => False, ⟨true, true, trivial⟩, fun ⟨_, _, h⟩ => h⟩

/-- ¶8. What holds in every situation is certain, asleep or awake. -/
theorem a5 {W E : Type} (seen : W → E) (p : W → Prop) (w : W) (everywhere : ∀ v, p v) :
    Certain seen p w :=
  fun v _ => everywhere v

/-- ¶9. A sum does not differ from one situation to another, but what I make of it
may. If I could be so made as to have this very conviction and be wrong, the
conviction does not make me certain. -/
theorem a6 {Nature State : Type} (state : Nature → State) (rightAbout : Nature → Prop)
    (mine twisted : Nature) (same : state twisted = state mine) (wrong : ¬ rightAbout twisted) :
    ¬ Certain state rightAbout mine :=
  fun h => wrong (h twisted same)

/-- ¶9. From "goodness would not let me always err" and "I sometimes err" nothing
follows about whether it lets me always err. A standard can forbid the one and
allow the other. -/
theorem a7_refutes_parity :
    ∃ allows : (Fin 10 → Bool) → Prop,
      ¬ allows (fun _ => false) ∧ allows (fun i => decide (i ≠ 0)) :=
  ⟨fun right => ∃ i, right i = true, fun ⟨_, h⟩ => Bool.false_ne_true h, 1, by decide⟩

/-- ¶10. "The less power my maker had, the likelier that I am always deceived."
Let a maker of power `n` be able to make the designs `0` to `n`, and let only the
simplest be sound. Then the weakest maker cannot make a deceived mind, and a
stronger one can. -/
theorem a8_refutes_monotone :
    ∃ sound : Nat → Prop,
      (∀ d, d ≤ 0 → sound d) ∧ ∃ d, d ≤ 9 ∧ ¬ sound d :=
  ⟨fun d => d = 0, fun _ h => Nat.le_zero.1 h, 9, Nat.le_refl 9, by decide⟩

/-- It does follow where soundness is hard to make: if a design is sound only
past some level of skill, a maker below that level cannot make a sound mind. -/
theorem a8 (sound : Nat → Prop) (level power : Nat) (hard : ∀ d, sound d → level ≤ d)
    (weak : power < level) : ∀ d, d ≤ power → ¬ sound d :=
  fun d h s => Nat.not_le.2 weak (Nat.le_trans (hard d s) h)

/-- ¶11-12. Whoever assents only to what is certain assents to nothing false. -/
theorem a9 {W E : Type} (seen : W → E) (assent : (W → Prop) → Prop) (w : W)
    (careful : ∀ p, assent p → Certain seen p w) (p : W → Prop) (h : assent p) : p w :=
  careful p h w rfl

end Descartes.D1
