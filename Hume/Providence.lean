import Hume.Basic
import Hume.Dialogues

/-! Section XI: providence and a future state. -/

namespace Hume.H11

/-- What may be said of a cause known only by an effect: what every possible
cause of that effect has. -/
def Inferable {C E : Type} (yields : C → E → Prop) (e : E) (q : C → Prop) : Prop :=
  ∀ c, yields c e → q c

/-- §11 ¶105. If one cause of the effect lacks a quality, the effect does not
show that its cause has it. -/
theorem a1 {C E : Type} (yields : C → E → Prop) (e : E) (q : C → Prop) (bare : C)
    (enough : yields bare e) (lacks : ¬ q bare) : ¬ Inferable yields e q :=
  fun h => lacks (h bare enough)

/-- A cause is a power, an effect needs a power, and any cause with at least that
power yields it. From an effect of size `e` the causes that yield it include `e`
and everything above. -/
def yields (c e : Nat) : Prop := e ≤ c

/-- Alone, the effect shows nothing of how much power its cause had beyond `e`:
a cause with one more yields it too. -/
theorem a1_needs_no_preference (e : Nat) : ¬ Inferable yields e (fun c => c ≤ e) :=
  a1 yields e _ (e + 1) (by simp [yields]) (by omega)

/-- With a preference for the least cause that suffices, the cause is inferred to
be exactly proportioned to the effect, and no more. This is the rule Hume allows
himself and denies the theist: "ascribe to it such qualities only as are exactly
sufficient to produce the effect". -/
theorem a1_least_cause (e : Nat) (c : Nat) (h : yields c e) (least : ∀ c', yields c' e → c ≤ c') :
    c = e := by
  have := least e (by simp [yields]); simp [yields] at h; omega

/-- §11 ¶106-108. So no new effect can be drawn back out of the cause: among the
possible causes is one that does this much and nothing more. -/
theorem a2 {E : Type} (seen new : E) (distinct : new ≠ seen) :
    ∃ cause : E → Prop, cause seen ∧ ¬ cause new :=
  ⟨fun e => e = seen, rfl, distinct⟩

/-- §11 ¶112. From a footprint to the other foot, through what is known of the
kind: one man has been met with two feet, and the kind is uniform in this. -/
theorem a3 {Thing : Type} (man twoFeet : Thing → Prop)
    (uniform : ∀ x y, man x → man y → twoFeet x → twoFeet y)
    (met walker : Thing) (hm : man met) (two : twoFeet met) (hw : man walker) : twoFeet walker :=
  uniform met walker hm hw two

/-- Where the kind is not uniform the inference is a proportion, not a certainty:
of a hundred men met, ninety-nine on two feet. Each further footprint is two-footed
with probability 99 in 100. -/
theorem a3_needs_uniform_kind :
    let men : List Nat := List.replicate 99 2 ++ [1]
    (men.filter (· = 2)).length < men.length ∧ 99 * men.length = 100 * (men.filter (· = 2)).length := by
  decide

/-- §11 ¶113. The Deity falls under no kind, so analogy gives nothing, if analogy
runs only through kinds. -/
theorem a4 {Thing Kind : Type} (kind : Thing → Kind → Prop) (analogy : Thing → Prop)
    (throughKind : ∀ x, analogy x → ∃ k, kind x k) (god : Thing) (unique : ∀ k, ¬ kind god k) :
    ¬ analogy god :=
  fun h => let ⟨k, hk⟩ := throughKind god h; unique k hk

/-- A thing with no fellow of its kind can still share features with others. The
universe of the *Dialogues* is a vector of features no other thing has, and still
has two places of likeness with a house. -/
theorem a4_needs_kinds :
    (∀ other ∈ [Hume.D.house, Hume.D.ship, Hume.D.eye], other ≠ Hume.D.cosmos) ∧
      0 < Hume.D.sim Hume.D.house Hume.D.cosmos := by
  decide

/-- §11 ¶114. What people do follows what they believe, warranted or not. -/
theorem a5 {Belief Act : Type} (does : Belief → Act) (warranted mistaken : Belief)
    (same_content : warranted = mistaken) : does warranted = does mistaken :=
  congrArg does same_content

/-- §11 ¶115. If a cause is inferred only from pairs often met together, an effect
of a kind never met before supports no cause at all. -/
theorem a6 {Kind : Type} (met : Kind → Kind → Prop) (world : Kind)
    (new : ∀ cause, ¬ met cause world) : ¬ ∃ cause, met cause world :=
  fun ⟨c, h⟩ => new c h

end Hume.H11
