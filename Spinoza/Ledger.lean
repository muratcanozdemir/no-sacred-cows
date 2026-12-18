import Spinoza.Parts
import Spinoza.Parallel

/-! The rest of Part I, and a second pass over earlier results with Axiom 5. -/

namespace Spinoza

variable (W : World)

/-- A5: what is conceived through something else shares something with it.
"Having something in common" is read as sharing an attribute. -/
def A5 : Prop :=
  ∀ x y, W.conceivedThrough x y → x ≠ y → ∃ a, W.has x a ∧ W.has y a

/-- D2: limited by another of the same nature. -/
def Limited (s : W.Thing) : Prop :=
  ∃ t, Substance W t ∧ t ≠ s ∧ ∃ a, W.has s a ∧ W.has t a

/-- D7: free is what only its own nature determines. -/
def Free (x : W.Thing) : Prop := W.causes x x ∧ ∀ y, W.causes y x → y = x

/-- The converse of A4, used in the proof of P25. -/
def ConceptionIsCausal : Prop := ∀ x y, W.conceivedThrough x y → W.causes y x

variable {W : World}

/-- P3 in general: nothing in common, no causation. -/
theorem p3_general (a4 : CausalAxiom W) (a5 : A5 W) {x y : W.Thing} (hne : x ≠ y)
    (none_common : ¬ ∃ a, W.has x a ∧ W.has y a) : ¬ W.causes x y :=
  fun h =>
    let ⟨a, hy, hx⟩ := a5 y x (a4 x y h) (fun e => hne e.symm)
    none_common ⟨a, hx, hy⟩

/-- P2 fails if "different attributes" means only "not all the same". -/
theorem p2_weak_reading_fails :
    (∃ a, ¬ (leibniz.has false a ↔ leibniz.has true a)) ∧
    (∃ a, leibniz.has false a ∧ leibniz.has true a) := by
  refine ⟨⟨(0 : Fin 3), fun h => ?_⟩, ⟨(1 : Fin 3), ?_, ?_⟩⟩
  · exact (h.mp (by show (0 : Fin 3) ≠ 2; decide)) rfl
  · show (1 : Fin 3) ≠ 2; decide
  · show (1 : Fin 3) ≠ 0; decide

/-- P8 from P5. -/
theorem p8 (h5 : NoSharedAttribute W) {s : W.Thing} (hs : Substance W s) :
    ¬ Limited W s :=
  fun ⟨t, ht, hne, a, hsa, hta⟩ => hne (h5 t s a ht hs hta hsa)

/-- Note I to P8 says infinity follows from P7 alone. It does not: here every
substance is its own cause and one is still limited by another. -/
def selfCausedTwins : World := { twins with causes := Eq, conceivedThrough := Eq }

theorem p8_not_from_p7 :
    (∀ s, Substance selfCausedTwins s → selfCausedTwins.causes s s) ∧
    Substance selfCausedTwins false ∧ Limited selfCausedTwins false :=
  have sub : ∀ x : Bool, Substance selfCausedTwins x :=
    fun _ => ⟨rfl, rfl, fun _ h => h.symm, fun _ h => h.symm⟩
  ⟨fun _ _ => rfl, sub false, true, sub true,
   fun h => Bool.noConfusion h, (), trivial, trivial⟩

/-- P17: a substance is free. -/
theorem p17 (a4 : CausalAxiom W) (psr : SufficientReason W) {s : W.Thing}
    (hs : Substance W s) : Free W s :=
  ⟨p7 a4 psr hs, fun _ h => no_external_cause a4 hs h⟩

/-- P17 corollary II and P32: what God causes, other than God, is not free. -/
theorem only_god_free {g x : W.Thing} (causesAll : ∀ y, W.causes g y)
    (hx : Free W x) : x = g :=
  (hx.2 g (causesAll x)).symm

/-- P16 corollary I, by way of the converse of A4. -/
theorem god_causes_all (conv : ConceptionIsCausal W) {g : W.Thing}
    (all : ∀ x, W.conceivedThrough x g) : ∀ x, W.causes g x :=
  fun x => conv x g (all x)

/-- The same converse supplies the missing half of II, P7. -/
theorem parallel_from_converse (conv : ConceptionIsCausal W) {I : Type}
    (idea : W.Thing → I) (depends : I → I → Prop)
    (true_ideas : ∀ x y, depends (idea x) (idea y) → W.conceivedThrough y x) :
    CausesFollowIdeas ⟨W.Thing, I, idea, W.causes, depends⟩ :=
  fun x y h => conv y x (true_ideas x y h)

/-! ### A world with God, modes, and Axiom 5 -/

/-- Like `creation`, but every mode has God's attributes. -/
def cosmos (M : Type) : World := { creation M with has := fun _ _ => True }

theorem cosmos_god (M : Type) : Substance (cosmos M) none :=
  ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩

theorem cosmos_satisfies (M : Type) :
    GodExists (cosmos M) ∧ AttrDiscernible (cosmos M) ∧
    NoStrictInclusion (cosmos M) ∧ CausalAxiom (cosmos M) ∧ A5 (cosmos M) ∧
    SufficientReason (cosmos M) ∧ Exhaustive (cosmos M) ∧
    ConceptionIsCausal (cosmos M) := by
  have sub : ∀ s, Substance (cosmos M) s → s = none := fun _ hs => hs.1
  refine ⟨⟨none, cosmos_god M, fun _ => trivial⟩, ?_, ?_, fun _ _ h => h,
    fun _ _ _ _ => ⟨(0 : Nat), trivial, trivial⟩, fun _ => ⟨none, rfl⟩, ?_,
    fun _ _ h => h⟩
  · intro s t hs ht _
    rw [sub s hs, sub t ht]
  · intro _ _ _ _ _ _ _
    trivial
  · intro x
    cases x with
    | none => exact Or.inl (cosmos_god M)
    | some m =>
      exact Or.inr ⟨none, cosmos_god M, Option.some_ne_none m, rfl, rfl⟩

/-- `modes_not_fixed` survives Axiom 5. -/
theorem modes_still_not_fixed :
    (∀ x : (cosmos Empty).Thing, x = none) ∧
    (∃ x : (cosmos Unit).Thing, x ≠ none) :=
  modes_not_fixed

/-! ### Each mode caused by the next one, not by God -/

def chain : World where
  Thing := Option Nat
  Attr := Nat
  isIn := fun _ y => y = none
  conceivedThrough := fun x y =>
    match x with
    | none => y = none
    | some n => y = none ∨ y = some (n + 1)
  causes := fun x y =>
    match y with
    | none => x = none
    | some n => x = some (n + 1)
  has := fun _ _ => True

theorem chain_god : Substance chain none :=
  ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩

theorem chain_satisfies :
    GodExists chain ∧ CausalAxiom chain ∧ A5 chain ∧ SufficientReason chain ∧
    Exhaustive chain := by
  refine ⟨⟨none, chain_god, fun _ => trivial⟩, ?_,
    fun _ _ _ _ => ⟨(0 : Nat), trivial, trivial⟩, ?_, ?_⟩
  · intro x y h
    cases y with
    | none => exact h
    | some n => exact Or.inr h
  · intro x
    cases x with
    | none => exact ⟨none, rfl⟩
    | some n => exact ⟨some (n + 1), rfl⟩
  · intro x
    cases x with
    | none => exact Or.inl chain_god
    | some n =>
      exact Or.inr ⟨none, chain_god, Option.some_ne_none n, rfl, Or.inl rfl⟩

/-- P25 needs the converse of A4: all is conceived through God, yet God is not
the cause of mode 0. -/
theorem p25_needs_converse :
    (∀ x, chain.conceivedThrough x none) ∧ ¬ chain.causes none (some 0) :=
  ⟨fun x => match x with
    | none => rfl
    | some _ => Or.inl rfl,
   fun h => Option.some_ne_none 1 (Eq.symm h)⟩

/-- P36 does not follow from these premises: mode 0 has no effect. -/
theorem p36_fails : ¬ ∃ y, chain.causes (some 0) y := by
  intro ⟨y, h⟩
  cases y with
  | none => exact Option.some_ne_none 0 h
  | some n => exact Nat.succ_ne_zero n (Option.some.inj h).symm

end Spinoza
