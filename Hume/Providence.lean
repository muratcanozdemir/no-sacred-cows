import Hume.Basic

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

/-- A preference for some causes over others, such as for the simplest or best,
can license more than the effect alone does. -/
theorem a1_needs_no_preference :
    ∃ (yields : Bool → Unit → Prop) (preferred q : Bool → Prop),
      ¬ Inferable yields () q ∧ ∀ c, yields c () → preferred c → q c :=
  ⟨fun _ _ => True, fun c => c = true, fun c => c = true,
    fun h => Bool.false_ne_true (h false trivial), fun _ _ h => h⟩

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

theorem a3_needs_uniform_kind :
    ∃ man twoFeet : Bool → Prop, man false ∧ twoFeet false ∧ man true ∧ ¬ twoFeet true :=
  ⟨fun _ => True, fun x => x = false, trivial, rfl, trivial, by simp⟩

/-- §11 ¶113. The Deity falls under no kind, so analogy gives nothing, if analogy
runs only through kinds. -/
theorem a4 {Thing Kind : Type} (kind : Thing → Kind → Prop) (analogy : Thing → Prop)
    (throughKind : ∀ x, analogy x → ∃ k, kind x k) (god : Thing) (unique : ∀ k, ¬ kind god k) :
    ¬ analogy god :=
  fun h => let ⟨k, hk⟩ := throughKind god h; unique k hk

/-- A thing with no fellow of its kind can still share features with others. -/
theorem a4_needs_kinds :
    ∃ (kind : Fin 3 → Fin 3) (orderly : Fin 3 → Prop),
      (∀ x, kind x = kind 0 → x = 0) ∧ orderly 0 ∧ orderly 1 :=
  ⟨id, fun _ => True, fun _ h => h, trivial, trivial⟩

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
