import Kant.Basic

/-! The Preface and the first Section: the good will, duty, and the first
statement of the law. -/

namespace Kant.K0

/-- Preface ¶7. What holds only because of something that could have been
otherwise is not necessary. So a necessary law does not rest on it. -/
theorem a1 {World : Type} (law ground : World → Prop) (rests : ∀ w, law w ↔ ground w)
    (contingent : ∃ w, ¬ ground w) : ¬ ∀ w, law w :=
  fun necessary => contingent.elim fun w h => h ((rests w).1 (necessary w))

/-- "Rests on" must mean that the law fails where the ground does. A law may be
known from experience and still hold everywhere. -/
theorem a1_needs_dependence :
    ∃ law ground : Bool → Prop, (∀ w, ground w → law w) ∧ (∃ w, ¬ ground w) ∧ ∀ w, law w :=
  ⟨fun _ => True, fun w => w = true, fun _ _ => trivial, ⟨false, Bool.false_ne_true⟩, fun _ => trivial⟩

/-- Preface ¶9. A principle other than the moral law can agree with it in every
case that has so far come up and part from it in one that has not. -/
theorem a2 (law : Nat → Bool) (n : Nat) :
    ∃ other : Nat → Bool, (∀ i, i < n → other i = law i) ∧ other n ≠ law n := by
  refine ⟨fun i => if i < n then law i else !law i, fun i hi => ?_, ?_⟩
  · simp [hi]
  · simp

/-- Kant says such a principle "will also often produce actions which contradict"
the law. Nothing makes it often: two different principles may agree on every
case that ever arises. -/
theorem a2_refutes_often :
    ∃ (law other : Nat → Bool) (arises : Nat → Prop), law ≠ other ∧
      (∃ i, arises i) ∧ ∀ i, arises i → other i = law i :=
  ⟨fun _ => true, fun i => decide (i = 0), fun i => i = 0,
    fun h => by have := congrFun h 1; simp at this, ⟨0, rfl⟩, fun i h => by simp [h]⟩

/-- Preface ¶13. That a principle gives the right answers where it is applied
does not show it is the right principle. -/
theorem a3 (answers : List (Nat × Bool)) (p : Nat → Bool)
    (fits : ∀ c ∈ answers, p c.1 = c.2) (new : Nat) (unseen : ∀ c ∈ answers, c.1 ≠ new) :
    ∃ q : Nat → Bool, (∀ c ∈ answers, q c.1 = c.2) ∧ q ≠ p := by
  refine ⟨fun i => if i = new then !p i else p i, fun c hc => ?_, fun h => ?_⟩
  · simp [unseen c hc, fits c hc]
  · have := congrFun h new; simp at this

end Kant.K0

namespace Kant.K1

/-- Good without qualification: good in every setting. -/
def Unqualified {T S : Type} (good : T → S → Prop) (t : T) : Prop := ∀ s, good t s

/-- §I ¶18. A talent that is bad when the will using it is bad is not good without
qualification. -/
theorem a1 {T S : Type} (good : T → S → Prop) (badWill : S → Prop) (talent : T)
    (spoiled : ∀ s, badWill s → ¬ good talent s) (occurs : ∃ s, badWill s) :
    ¬ Unqualified good talent :=
  fun h => occurs.elim fun s bad => spoiled s bad (h s)

/-- That one thing alone is good without qualification needs a spoiling case for
every other thing. The listed talents do not provide one for what is not listed. -/
theorem a1_needs_exhaustive :
    ∃ (good : Fin 3 → Bool → Prop), Unqualified good 0 ∧ ¬ Unqualified good 1 ∧ Unqualified good 2 :=
  ⟨fun t s => t = 1 → s = true, fun _ h => absurd h (by decide),
    fun h => Bool.false_ne_true (h false rfl), fun _ h => absurd h (by decide)⟩

/-- §I ¶19. Self-control serves a villain too, so it is not good without
qualification. -/
theorem a2 {S : Type} (good : S → Prop) (villain : S) (worse : ¬ good villain) :
    ¬ ∀ s, good s :=
  fun h => worse (h villain)

/-- §I ¶20. If the worth of a willing is fixed by the willing, what it brings
about neither adds to it nor takes from it. -/
theorem a3 {W R V : Type} (worth : W → R → V) (willingOnly : W → V)
    (fixed : ∀ w r, worth w r = willingOnly w) (w : W) (success failure : R) :
    worth w success = worth w failure := by rw [fixed, fixed]

/-- §I ¶22-23. Nature fits each organ to its purpose as well as can be. Instinct
would serve happiness better than reason does. So happiness is not what reason is
for. -/
theorem a4 {O P : Type} (quality : O → P → Nat) (purposeOf : O → P → Prop)
    (fitted : ∀ o p, purposeOf o p → ∀ o', quality o' p ≤ quality o p)
    (reason instinct : O) (happiness : P)
    (better : quality reason happiness < quality instinct happiness) :
    ¬ purposeOf reason happiness :=
  fun h => Nat.not_le.2 better (fitted _ _ h instinct)

/-- Without the principle that nature never uses a worse instrument, a poor
instrument can still be for its purpose. -/
theorem a4_needs_fitness :
    ∃ (quality : Bool → Nat) (isFor : Bool → Prop), quality true < quality false ∧ isFor true :=
  ⟨fun o => if o then 0 else 1, fun o => o = true, by decide, rfl⟩

/-- §I ¶24. Reason is for something. It is for happiness or for making the will
good. It is not for happiness. -/
theorem a5 {P : Type} (purpose : P → Prop) (happiness goodWill : P)
    (some_ : ∃ p, purpose p) (only : ∀ p, purpose p → p = happiness ∨ p = goodWill)
    (not_ : ¬ purpose happiness) : purpose goodWill := by
  obtain ⟨p, h⟩ := some_
  rcases only p h with rfl | rfl
  · exact absurd h not_
  · exact h

/-- If a third purpose is open, ruling out happiness leaves the good will
unshown. -/
theorem a5_needs_two :
    ∃ (purpose : Fin 3 → Prop), (∃ p, purpose p) ∧ ¬ purpose 0 ∧ ¬ purpose 1 :=
  ⟨fun p => p = 2, ⟨2, rfl⟩, by decide, by decide⟩

/-- What moved an act. -/
structure Motive where
  duty : Bool
  inclination : Bool

/-- §I ¶26. The honest dealer. What is done, and that it is what duty asks, leaves
open why it was done. -/
theorem a6 {Deed : Type} (deed : Motive → Deed) (same : ∀ m n, deed m = deed n) :
    ∃ m n : Motive, deed m = deed n ∧ m.duty ≠ n.duty :=
  ⟨⟨true, false⟩, ⟨false, true⟩, same _ _, by decide⟩

/-- §I ¶27-28. Moral worth requires the motive of duty, so an act done from
inclination alone has none. -/
theorem a7 (worth : Motive → Prop) (needsDuty : ∀ m, worth m → m.duty = true) :
    ¬ worth ⟨false, true⟩ :=
  fun h => Bool.false_ne_true (needsDuty _ h)

/-- Kant's examples remove inclination to show duty at work. Two readings agree
on all of them and differ on an act where both motives are present: worth needs
duty only to be there, or duty to be there with no inclination. -/
theorem a7_needs_reading :
    ∃ present pure_ : Motive → Prop,
      (∀ m : Motive, m.inclination = false ∨ m.duty = false → (present m ↔ pure_ m)) ∧
      present ⟨true, true⟩ ∧ ¬ pure_ ⟨true, true⟩ := by
  refine ⟨fun m => m.duty = true, fun m => m.duty = true ∧ m.inclination = false,
    fun m h => ?_, rfl, fun h => Bool.noConfusion h.2⟩
  rcases h with h | h <;> simp [h]

/-- §I ¶29. Where discontent leads to transgression, keeping one's duty requires
contentment; and what duty requires is itself a duty. -/
theorem a8 {S : Type} (ought : (S → Prop) → Prop)
    (transfer : ∀ p q : S → Prop, ought q → (∀ s, q s → p s) → ought p)
    (content keeps : S → Prop) (h : ought keeps) (tempts : ∀ s, ¬ content s → ¬ keeps s) :
    ought content :=
  transfer _ _ h fun s k => Classical.byContradiction fun n => tempts s n k

/-- Kant says discontent "might easily" tempt. A temptation can be resisted, and
then duty is kept without contentment. -/
theorem a8_needs_necessity :
    ∃ content keeps : Fin 2 → Prop, (∃ s, ¬ content s ∧ ¬ keeps s) ∧ ∃ s, ¬ content s ∧ keeps s :=
  ⟨fun _ => False, fun s => s = 1, ⟨0, id, by decide⟩, 1, id, rfl⟩

/-- §I ¶30. Only what can be done at will can be commanded. Love as a feeling
cannot, so the command to love is not a command to feel. -/
theorem a9 {Act : Type} (commanded atWill : Act → Prop)
    (oughtCan : ∀ a, commanded a → atWill a) (affection : Act) (no : ¬ atWill affection) :
    ¬ commanded affection :=
  fun h => no (oughtCan _ h)

/-- §I ¶31-33. Whatever an act brings about could have been brought about
without a good will. So its worth as willed does not come from that. -/
theorem a10 {Cause Effect : Type} (brings : Cause → Effect → Prop) (goodWill : Cause → Prop)
    (other : ∀ e, ∃ c, ¬ goodWill c ∧ brings c e) (peculiar : Effect → Prop)
    (only : ∀ e, peculiar e → ∀ c, brings c e → goodWill c) : ∀ e, ¬ peculiar e :=
  fun e h => (other e).elim fun c ⟨bad, b⟩ => bad (only e h c b)

/-- §I ¶31. A will is fixed by a formal principle or a material one. Acting from
duty sets the material aside. -/
theorem a11 (formal material fromDuty : Prop) (determined : formal ∨ material)
    (withdrawn : fromDuty → ¬ material) (h : fromDuty) : formal :=
  determined.elim id fun m => absurd m (withdrawn h)

/-- §I ¶32. Duty is acting from respect for the law: it follows if worth needs
duty, and duty is moved by nothing but the law. -/
theorem a12 {Spring : Type} (moves : Spring → Prop) (lawItself inclination : Spring)
    (only : ∀ s, s = lawItself ∨ s = inclination) (excluded : ¬ moves inclination)
    (something : ∃ s, moves s) : moves lawItself := by
  obtain ⟨s, h⟩ := something
  rcases only s with rfl | rfl
  · exact h
  · exact absurd h excluded

/-- The two earlier propositions say worth lies in duty and in the maxim, not in
effects. They leave room for a third spring beside law and inclination. -/
theorem a12_needs_two_springs :
    ∃ moves : Fin 3 → Prop, ¬ moves 1 ∧ (∃ s, moves s) ∧ ¬ moves 0 :=
  ⟨fun s => s = 2, by decide, ⟨2, rfl⟩, by decide⟩

/-- A candidate supreme law: which maxims it lets stand. -/
abbrev Law (M : Type) := M → Prop

/-- §I ¶34. A law with no particular content still has to say which maxims it
rules out. If it may not look at what a maxim wants, only at whether it could be a
law, it is still open which test of that is meant: two tests of form alone
disagree. So "conformity to law in general" does not yet give one principle. -/
theorem a13_refutes_unique :
    ∃ (universal₁ universal₂ : Law (Maxim Bool)),
      (∀ m, universal₁ m ↔ ¬ Inconceivable m everyone) ∧
      (∀ m, universal₂ m ↔ ¬ SelfDefeating m everyone true) ∧
      universal₁ (onlyIfAlone Bool) ∧ ¬ universal₂ (onlyIfAlone Bool) :=
  ⟨_, _, fun _ => Iff.rfl, fun _ => Iff.rfl, fun h => h trivial,
    fun h => h fun w => Bool.noConfusion (w false trivial)⟩

/-- What does follow: if the only law is that every maxim acted on could be a
law, then a maxim that could not is not to be acted on. -/
theorem a13 {M : Type} (couldBeLaw actOn : Law M) (conform : ∀ m, actOn m → couldBeLaw m)
    (m : M) (no : ¬ couldBeLaw m) : ¬ actOn m :=
  fun h => no (conform m h)

/-- §I ¶34-35. Under a law of false promising no promise would be believed, so the
maxim could not be that law: there would be nothing to promise with. -/
theorem a14 {A : Type} (me : A) :
    Inconceivable (falsePromise A) everyone ∧ SelfDefeating (falsePromise A) everyone me :=
  ⟨fun ⟨_, h⟩ => h trivial, fun ⟨_, h⟩ => h trivial⟩

/-- It takes people who learn what the law is. Where they go on believing, the
universal false promise still pays. -/
theorem a14_needs_disbelief :
    ∃ m : Maxim Bool, (∀ p, m.works p true) ∧ m.works everyone true :=
  ⟨⟨fun _ => True, fun _ _ => True⟩, fun _ => trivial, trivial⟩

end Kant.K1
