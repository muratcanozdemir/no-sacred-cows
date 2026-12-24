

/-! # *Three Dialogues*, the First: heat and pain

Berkeley, *Three Dialogues between Hylas and Philonous* (1713), Project Gutenberg 4724,
the First Dialogue's argument from pain, read in full: "it follows that this same simple
idea is both the intense heat immediately perceived, and the pain; and, consequently,
that the intense heat immediately perceived is nothing distinct from a particular sort of
pain." Hylas: "the least pain cannot exist unperceived; whatever, therefore, degree of heat
is a pain exists only in the mind. But, as for all other degrees of heat, nothing obliges
us to think the same of them." And of warmth: "I could rather call it an indolence. It
seems to be nothing more than a privation of both pain and pleasure." -/

namespace Berkeley

section Degrees
variable (Painful InMind : Nat → Prop)

/-- Pain exists only in a perceiving mind. -/
def PainInMind : Prop := ∀ d, Painful d → InMind d

/-- A quality is in the mind or out of it whatever its degree. -/
def SameAtEveryDegree : Prop := ∀ d e, InMind d → InMind e

/-- If some degree is painful, and the status of a quality does not vary with degree,
every degree of heat is in the mind. -/
theorem all_degrees_in_mind (p : PainInMind Painful InMind)
    (u : SameAtEveryDegree InMind) (d : Nat) (some : ∃ e, Painful e) : InMind d :=
  let ⟨e, he⟩ := some
  u e d (p e he)

/-- Hylas keeps the lesser degrees by a threshold: painful and in the mind from five up,
and out of it below. Nothing in the pain argument excludes it; the premise that the
status does not change with the degree does. -/
theorem degrees_needs_same_status :
    ∃ (Painful InMind : Nat → Prop), PainInMind Painful InMind ∧ (∃ e, Painful e) ∧
      ¬ SameAtEveryDegree InMind :=
  ⟨fun d => 5 ≤ d, fun d => 5 ≤ d, fun _ h => h, ⟨5, by decide⟩,
    fun u => by have := u 5 0 (by decide); revert this; decide⟩

end Degrees

section Tone
inductive Tone | pain | pleasure | indolence

variable (tone : Nat → Tone) (InMind : Nat → Prop)

/-- What has a pleasant or painful tone is in the mind. -/
def ToneInMind : Prop := ∀ d, tone d ≠ .indolence → InMind d

/-- If warmth is a pleasure, it is in the mind with the heat that hurts; if it is an
indolence, a privation of both, nothing puts it there. -/
theorem warmth_in_mind_needs_pleasure :
    ∃ (tone : Nat → Tone) (InMind : Nat → Prop), ToneInMind tone InMind ∧
      tone 2 = .indolence ∧ ¬ InMind 2 :=
  ⟨fun d => if d = 2 then .indolence else .pain, fun d => d ≠ 2,
    fun d h => by intro e; subst e; simp at h, rfl, fun h => h rfl⟩

end Tone

section Components
/-- One sensation, a single item, with a degree of heat and a tone as two aspects. That
it is perceived at once as one thing does not make the two aspects one quality: they are
different functions of it. -/
theorem one_sensation_needs_one_quality :
    ∃ (heat tone : Nat × Bool → Nat), (∃ s : Nat × Bool, heat s ≠ tone s) :=
  ⟨Prod.fst, fun s => if s.2 then 1 else 0, (0, true), by decide⟩

end Components

end Berkeley
