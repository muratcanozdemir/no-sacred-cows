import Anselm.Basic

/-! # Proslogion IV and XV: two ways of thinking, and what exceeds thought

Latin: Anselm, *Proslogion* (thelatinlibrary.com, read in full), chapters II to IV
and XV. Translation for the quotations below: S. N. Deane (1903).

IV: "Aliter enim cogitatur re, cum vox eam significans cogitatur, aliter cum id
ipsum quod res est intelligitur" ("a thing is thought in one way when the word
for it is thought, in another when what the thing is is understood"). The fool
thinks it in the first way; nobody who understands what God is can think it in
the second.

XV: "non solum es quo maius cogitari nequit, sed es quiddam maius quam cogitari
possit" ("you are not only that than which nothing greater can be conceived,
but something greater than can be conceived"). -/

namespace Anselm

/-- The two ways of IV. -/
inductive Way | word | thing

variable {α : Type} (G : α → α → Prop) (E : α → Prop)

section Ways
variable (N : Way → α → Prop)

/-- The fool says it, so thinks it in the first way (IV). -/
def FoolSpeaks : Prop := ∀ x, Unsurpassed G x → N .word x

/-- Whoever understands what the unsurpassed is cannot think it not to be, in
the second way (IV, last lines). -/
def NotByUnderstanding : Prop := ∀ x, Unsurpassed G x → ¬ N .thing x

/-- IV leaves the conclusion open: the fool can say it, Anselm can say that
understanding forbids it, and the unsurpassed need not exist. -/
theorem fool_and_anselm_consistent :
    ∃ (G : Unit → Unit → Prop) (E : Unit → Prop) (N : Way → Unit → Prop),
      Conceivable G ∧ FoolSpeaks G N ∧ NotByUnderstanding G N ∧ ∀ x, ¬ E x := by
  refine ⟨fun _ _ => False, fun _ => False, fun w _ => w = .word, ?_, ?_, ?_, ?_⟩
  · exact ⟨(), fun _ h => h⟩
  · exact fun _ _ => rfl
  · exact fun _ _ h => Way.noConfusion h
  · exact fun _ h => h

/-- What IV is for: if "cannot be thought not to exist" of III were read in the
first way, the fool's own utterance would refute it. -/
theorem word_reading_refuted (c : Conceivable G) (fool : FoolSpeaks G N)
    (read : ∀ x, Unsurpassed G x → ¬ N .word x) : False := by
  obtain ⟨x, hx⟩ := c
  exact read x hx (fool x hx)

/-- And so the bridge from III to II is the premise that what does not exist can
be thought not to, in the second way. For what cannot be so thought, this premise
is the conclusion. -/
theorem bridge_is_the_conclusion (x : α) (h : ¬ N .thing x) :
    (¬ E x → N .thing x) ↔ E x :=
  ⟨fun b => Classical.byContradiction fun ne => h (b ne), fun e ne => absurd e ne⟩

/-- IV, then, does not carry III to II. -/
theorem fourth_does_not_bridge :
    ∃ (G : Unit → Unit → Prop) (E : Unit → Prop) (N : Way → Unit → Prop),
      Conceivable G ∧ NotByUnderstanding G N ∧ ¬ (∀ x, ¬ E x → N .thing x) := by
  refine ⟨fun _ _ => False, fun _ => False, fun w _ => w = .word, ?_, ?_, ?_⟩
  · exact ⟨(), fun _ h => h⟩
  · exact fun _ _ h => Way.noConfusion h
  · intro b
    exact Way.noConfusion (b () id)

end Ways

/-! ### XV: greater than can be conceived

`Grasp x`: `x` is conceived as it is. II needs only that the unsurpassed is in
the understanding, which the fool's hearing the words gives. -/

section Fifteen
variable (Grasp : α → Prop)

/-- If "in the understanding" of II meant grasped as it is, XV would be
inconsistent with II. -/
theorem fifteen_against_grasp (c : Conceivable G)
    (inUnderstanding : ∀ x, Unsurpassed G x → Grasp x)
    (xv : ∀ x, Unsurpassed G x → ¬ Grasp x) : False := by
  obtain ⟨x, hx⟩ := c
  exact xv x hx (inUnderstanding x hx)

/-- Read as understanding the description, both hold: the unsurpassed is
understood by its description and not grasped as it is. -/
theorem fifteen_with_description :
    ∃ (G : Nat → Nat → Prop) (Desc Grasp : Nat → Prop),
      (∃ x, Unsurpassed G x ∧ Desc x) ∧ (∀ x, Unsurpassed G x → ¬ Grasp x) ∧
      ∀ n, Grasp n → ∃ m, G m n :=
  ⟨fun m n => n < m ∧ n ≠ 0 ∨ m = 0 ∧ n ≠ 0 ∧ False,
    fun n => n = 0, fun n => n ≠ 0,
    ⟨0, fun y h => by omega, rfl⟩,
    fun x hx g => by
      have := hx (x + 1) (Or.inl ⟨Nat.lt_succ_self x, g⟩)
      exact this,
    fun n gn => ⟨n + 1, Or.inl ⟨Nat.lt_succ_self n, gn⟩⟩⟩

end Fifteen

end Anselm
