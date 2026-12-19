import Descartes.Basic

/-! The fourth Meditation: how a creature of a veracious God can err. -/

namespace Descartes.D4

/-- ¶69-70. God gives no faculty that errs when used rightly, if giving one would
be deceiving. -/
theorem a1 {Faculty : Type} (given errsRightlyUsed : Faculty → Prop) (deceives : Prop)
    (wouldDeceive : ∀ f, given f → errsRightlyUsed f → deceives) (veracious : ¬ deceives) :
    ∀ f, given f → ¬ errsRightlyUsed f :=
  fun f g e => veracious (wouldDeceive f g e)

/-- ¶71-72. Being finite does not by itself make error likely or even possible: a
mind that knows little and judges only what it knows never errs. -/
theorem a2_refutes_finitude :
    ∃ (knows judges true_ : Nat → Prop),
      (∃ p, ¬ knows p) ∧ (∀ p, judges p → knows p) ∧ (∀ p, knows p → true_ p) ∧
      ∀ p, judges p → true_ p :=
  ⟨fun p => p = 0, fun p => p = 0, fun p => p = 0,
    ⟨1, Nat.one_ne_zero⟩, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- ¶73. That I see no reason for a thing does not show that there is none, when
there are reasons I cannot see. -/
theorem a3 :
    ∃ (reason seen : Nat → Prop), (∀ r, ¬ (reason r ∧ seen r)) ∧ ∃ r, reason r :=
  ⟨fun _ => True, fun _ => False, fun _ h => h.2, 0, trivial⟩

/-- ¶74. A whole with a flawed part can be better than one without, if the worth
of the whole is more than the sum of the parts'. -/
theorem a4 :
    ∃ worth : (Fin 2 → Nat) → Nat, worth (fun i => i.val) > worth (fun _ => 1) :=
  ⟨fun parts => if parts 0 = parts 1 then 0 else 1, by decide⟩

/-- Where worth adds up, mending a part never lowers it. -/
theorem a4_needs_nonadditive (a b mended : Nat) (better : b ≤ mended) : a + b ≤ a + mended :=
  Nat.add_le_add_left better a

/-- ¶75-79. Whoever assents only to what is clearly perceived never errs, provided
what is clearly perceived is true. -/
theorem a5 {P : Type} (assents clear true_ : P → Prop) (restraint : ∀ p, assents p → clear p)
    (rule : ∀ p, clear p → true_ p) : ∀ p, assents p → true_ p :=
  fun p h => rule p (restraint p h)

/-- Restraint alone does not do it, and the proviso is what is still to be
shown. -/
theorem a5_needs_rule :
    ∃ assents clear true_ : Unit → Prop,
      (∀ p, assents p → clear p) ∧ ¬ ∀ p, assents p → true_ p :=
  ⟨fun _ => True, fun _ => True, fun _ => False, fun _ _ => trivial, fun h => h () trivial⟩

/-- ¶80-83. Whoever wrongs me withholds what was owed. Nothing was owed. -/
theorem a6 (wronged : Prop) {Good : Type} (owed withheld : Good → Prop)
    (wrong : wronged → ∃ g, owed g ∧ withheld g) (nothing : ∀ g, ¬ owed g) : ¬ wronged :=
  fun h => (wrong h).elim fun g ⟨o, _⟩ => nothing g o

/-- ¶84. A clear perception has God for its author; God authors nothing false that
compels assent; so it is true. -/
theorem a7 {P : Type} (clear authored compels true_ : P → Prop)
    (author : ∀ p, clear p → authored p) (compelling : ∀ p, clear p → compels p)
    (veracious : ∀ p, authored p → compels p → true_ p) : ∀ p, clear p → true_ p :=
  fun p h => veracious p (author p h) (compelling p h)

/-- Authorship is not enough: ¶119-123 give God as author of sensations that
mislead. The premise must be about what compels. -/
theorem a7_needs_veracity :
    ∃ (clear authored true_ : Bool → Prop),
      (∀ p, clear p → authored p) ∧ (∀ p, authored p) ∧ clear false ∧ ¬ true_ false :=
  ⟨fun _ => True, fun _ => True, fun p => p = true, fun _ _ => trivial, fun _ => trivial,
    trivial, Bool.false_ne_true⟩

end Descartes.D4
