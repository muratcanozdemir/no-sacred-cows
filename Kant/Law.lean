import Kant.Basic

/-! The second Section, to the four examples: imperatives, the formula of the
law, and the law of nature. -/

namespace Kant.K2

/-- A motive as it is, and what self-examination shows of it. -/
structure Act where
  fromDuty : Bool
  seen : Bool

/-- §II ¶40. If what can be observed does not fix the motive, observation cannot
certify that an act was done from duty. -/
theorem a1 (certify : Bool → Bool) (sound : ∀ a : Act, certify a.seen = true → a.fromDuty = true)
    (a : Act) : certify a.seen ≠ true :=
  fun h => Bool.false_ne_true (sound ⟨false, a.seen⟩ h)

/-- Had self-examination reached the spring, it could certify. -/
theorem a1_needs_hidden :
    ∃ certify : Bool → Bool, ∀ a : Act, a.seen = a.fromDuty → certify a.seen = a.fromDuty :=
  ⟨id, fun _ h => h⟩

/-- §II ¶42. A rule that agrees with another in every case seen can part from it
in the next: what has been seen does not fix what holds of every rational being. -/
theorem a2 (rule : Nat → Bool) (n : Nat) :
    ∃ other : Nat → Bool, (∀ i, i < n → other i = rule i) ∧ other n ≠ rule n := by
  refine ⟨fun i => if i < n then rule i else !rule i, fun i hi => ?_, ?_⟩
  · simp [hi]
  · simp

/-- §II ¶43. An example shows what duty is only to one who can already tell a good
example from a bad one: the same examples fit different standards. -/
theorem a3 {C : Type} (examples : C → Prop) (new : C) (fresh : ¬ examples new) :
    ∃ s t : C → Prop, (∀ c, examples c → (s c ↔ t c)) ∧ s new ∧ ¬ t new :=
  ⟨fun _ => True, fun c => c ≠ new,
    fun c h => ⟨fun _ e => fresh (e ▸ h), fun _ => trivial⟩, trivial, fun h => h rfl⟩

/-- §II ¶54. A being whose will always does what reason shows to be good is
under no "ought": there is no gap for a command to close. -/
theorem a4 {World Act : Type} (good ought : Act → Prop) (does : World → Act → Prop)
    (command : ∀ a, ought a → good a ∧ ∃ w, ¬ does w a)
    (holy : ∀ w a, good a → does w a) : ∀ a, ¬ ought a :=
  fun a h => (command a h).2.elim fun w n => n (holy w a (command a h).1)

/-- §II ¶55-56. An imperative presents an act as necessary either for the sake of
something else or not. -/
theorem a5 {I E : Type} (forEnd : I → E → Prop) (i : I) :
    (∃ e, forEnd i e) ∨ ¬ ∃ e, forEnd i e := Classical.em _

/-- §II ¶63. One who wills an end, and is fully guided by reason, does
what achieves it, and so takes whatever is needed to achieve it. -/
theorem a6 {E M : Type} (wills : E → Prop) (achieves : (M → Prop) → E → Prop) (takes : M → Prop)
    (guided : ∀ e, wills e → achieves takes e) (e : E) (m : M)
    (needed : ∀ p, achieves p e → p m) (w : wills e) : takes m :=
  needed _ (guided e w)

/-- A will that reason does not wholly govern may will the end and leave the
means. -/
theorem a6_needs_rational :
    ∃ (wills : Unit → Prop) (achieves : (Unit → Prop) → Unit → Prop) (takes : Unit → Prop),
      wills () ∧ (∀ p, achieves p () → p ()) ∧ ¬ takes () :=
  ⟨fun _ => True, fun p _ => p (), fun _ => False, trivial, fun _ h => h, id⟩

/-- §II ¶64. Where it is not settled which of two states is happiness, and they
need different means, no means is needed for happiness however it turns out. -/
theorem a7 {M : Type} (need : Bool → M → Prop) (differ : ∀ m, ¬ (need true m ∧ need false m)) :
    ¬ ∃ m, ∀ conception, need conception m :=
  fun ⟨m, h⟩ => differ m ⟨h true, h false⟩

/-- Indefinite ends can still share a necessary means. -/
theorem a7_needs_no_shared_means :
    ∃ need : Bool → Bool → Prop, (∃ m, ∀ c, need c m) ∧ need true ≠ need false :=
  ⟨fun c m => m = true ∨ (c = true ∧ m = false), ⟨true, fun _ => .inl rfl⟩, fun h => by
    have := congrFun h false; simp at this⟩

/-- §II ¶66. A precept that binds only one who has a purpose can be escaped by
giving the purpose up. An unconditional one cannot. -/
theorem a8 {S : Type} (has binds : S → Prop) (conditional : ∀ s, binds s → has s)
    (gaveUp : S) (no : ¬ has gaveUp) : ¬ ∀ s, binds s :=
  fun h => no (conditional _ (h _))

/-- §II ¶69-70. If a categorical imperative adds to the law only that the maxim
conform to it, and the law has no condition to give it a content, what is left is
that the maxim conform to law as such. -/
theorem a9 {M C : Type} (conforms : M → (C → Prop) → Prop) (content : C → Prop)
    (law : (C → Prop) → Prop) (noContent : law content ↔ ∀ c, ¬ content c) (h : law content)
    (m : M) (universal : ∀ k, (∀ c, ¬ k c) → conforms m k) : conforms m content :=
  universal _ (noContent.1 h)

/-- Saying that only the form of law is left does not say which test of form: the
two that the examples use come apart. -/
theorem a9_refutes_unique :
    ∃ m : Maxim Bool, ¬ Inconceivable m everyone ∧ SelfDefeating m everyone true :=
  ⟨onlyIfAlone Bool, fun h => h trivial, fun h => Bool.noConfusion (h false trivial)⟩

/-- §II ¶71. If every duty is got from the one imperative, then what it does not
rule out is no breach of duty. -/
theorem a10 {M : Type} (forbidden rejected : M → Prop) (all : ∀ m, forbidden m → rejected m)
    (m : M) (passes : ¬ rejected m) : ¬ forbidden m :=
  fun h => passes (all m h)

/-- §II ¶72 gives the law of nature as another wording. It is another test. A law
permitting each to have no children can be willed where a law of nature that none
has children leaves no one to will anything. -/
theorem a11_refutes_equivalence :
    ∃ (permitted : (Bool → Prop) → Prop) (followed : (Bool → Prop) → Prop),
      (∀ law, permitted law) ∧ ¬ followed everyone :=
  ⟨fun _ => True, fun abstains => ∃ a, ¬ abstains a, fun _ => trivial, fun ⟨_, h⟩ => h trivial⟩

/-- The two tests agree where whatever is permitted to all is done by all. -/
theorem a11_needs_all_do {M : Type} (permitted done willable : M → Prop) (same : ∀ m, permitted m ↔ done m) (m : M) :
    (permitted m → willable m) ↔ (done m → willable m) := by rw [same]

/-- A feeling, and what it moves one to in a given state. -/
abbrev Law' (State : Type) := State → Bool

/-- §II ¶74, suicide. If the office of self-love is to further life in every
state, no system of nature can have a law by which self-love ends it in some
state. -/
theorem a12 {State : Type} (natural : Law' State → Prop)
    (office : ∀ law, natural law → ∀ s, law s = true) (despair : State) :
    ¬ ∃ law, natural law ∧ law despair = false :=
  fun ⟨law, n, h⟩ => Bool.false_ne_true (h ▸ office law n despair)

/-- Without that premise the law is coherent: self-love preserves life when life
promises more good than ill and ends it otherwise. No use of the act by others
defeats it, and it can be done whatever they do. -/
theorem a12_needs_office {A : Type} (me : A) :
    (∃ law : Law' Bool, law true = true ∧ law false = false) ∧
      ¬ Inconceivable (suicide A) everyone ∧ ¬ SelfDefeating (suicide A) everyone me :=
  ⟨⟨id, rfl, rfl⟩, fun h => h trivial, fun h => h trivial⟩

/-- §II ¶75, the false promise, on either reading. -/
theorem a13 {A : Type} (me : A) :
    Inconceivable (falsePromise A) everyone ∧ SelfDefeating (falsePromise A) everyone me :=
  ⟨fun ⟨_, h⟩ => h trivial, fun ⟨_, h⟩ => h trivial⟩

/-- The maxim must be tried as the law for those in its circumstances. Drawn so
narrowly that they are only me, it works as my solitary act does, and passes. -/
theorem a13_needs_wide_maxim {A : Type} (m : Maxim A) (me : A) (circumstance : A → Prop)
    (onlyMe : ∀ a, circumstance a ↔ a = me) :
    SelfDefeating m circumstance me ↔ SelfDefeating m (lone me) me := by
  have : circumstance = lone me := funext fun a => propext (onlyMe a)
  rw [this]

/-- One act, two descriptions, two verdicts. -/
theorem a13_needs_description :
    ∃ wide narrow : Bool → Prop, wide true ∧ narrow true ∧
      SelfDefeating (onlyIfAlone Bool) wide true ∧ ¬ SelfDefeating (onlyIfAlone Bool) narrow true :=
  ⟨everyone, lone true, trivial, rfl,
    fun h => Bool.noConfusion (h false trivial), fun h => h fun _ e => e⟩

/-- Willing: what a will must have, and what a law of nature would leave it. -/
def Unwillable {E : Type} (necessary kept : E → Prop) : Prop := ∃ e, necessary e ∧ ¬ kept e

/-- §II ¶76, talents. If a rational being necessarily wills that its powers be
developed, it cannot will a nature where they are left idle. -/
theorem a14 {E : Type} (necessary kept : E → Prop) (developed : E)
    (wills : necessary developed) (idle : ¬ kept developed) : Unwillable necessary kept :=
  ⟨developed, wills, idle⟩

/-- With no end that a will must have, nothing that can be conceived is beyond
willing. -/
theorem a14_needs_necessary_end {E : Type} (kept : E → Prop) :
    ¬ Unwillable (fun _ => False) kept := fun ⟨_, h, _⟩ => h

/-- §II ¶77, beneficence. A will that wills its ends wills the help they may
need; a law that none helps takes it away. -/
theorem a15 {E : Type} (necessary kept : E → Prop) (end_ help : E)
    (has : necessary end_) (mayNeed : necessary end_ → necessary help) (none : ¬ kept help) :
    Unwillable necessary kept :=
  ⟨help, mayNeed has, none⟩

/-- A being that can never need help, or would rather fail than be helped, finds
no contradiction. -/
theorem a15_needs_neediness :
    ∃ (necessary kept : Bool → Prop), necessary true ∧ ¬ kept false ∧ ¬ Unwillable necessary kept :=
  ⟨fun e => e = true, fun e => e = true, rfl, Bool.false_ne_true,
    fun ⟨_, n, k⟩ => k n⟩

/-- §II ¶78. A maxim that is condemned either cannot be thought as a law or can
be thought but not willed. -/
theorem a16 (thinkable willable : Prop) (condemned : ¬ (thinkable ∧ willable)) :
    ¬ thinkable ∨ (thinkable ∧ ¬ willable) := by
  by_cases h : thinkable
  · exact .inr ⟨h, fun w => condemned ⟨h, w⟩⟩
  · exact .inl h

/-- §II ¶78, last sentence. Four examples do not show that every duty is got this
way: a test can give all four and miss a fifth. -/
theorem a17_refutes_completeness :
    ∃ duty rejected : Fin 5 → Prop, (∀ i : Fin 5, i.val < 4 → duty i ∧ rejected i) ∧
      ∃ i, duty i ∧ ¬ rejected i :=
  ⟨fun _ => True, fun i => i.val < 4, fun _ h => ⟨trivial, h⟩, 4, trivial, by decide⟩

/-- §II ¶79. One who makes an exception of himself cannot also will, without
exception, that all keep the rule. -/
theorem a18 {A : Type} (keeps : A → Prop) (me : A) (law : ∀ a, keeps a) (exception : ¬ keeps me) :
    False := exception (law me)

/-- §II ¶80. A duty that binds whatever one wants is not one that binds because
one wants something. -/
theorem a19 {S : Type} (wants binds : S → Prop) (always : ∀ s, binds s) (s : S) (no : ¬ wants s) :
    ¬ ∀ t, binds t ↔ wants t :=
  fun h => no ((h s).1 (always s))

/-- §II ¶81. That a principle is got from a peculiarity of human nature does
not show it binds a being that lacks the peculiarity. -/
theorem a20 {B : Type} (human : B → Prop) (other : B) (not_ : ¬ human other) :
    ∃ holds : B → Prop, (∀ b, human b → holds b) ∧ ¬ holds other :=
  ⟨human, fun _ h => h, not_⟩

/-- Kant concludes that what is so derived cannot be a law for all. It can: the
same thing may hold of others for other reasons. -/
theorem a20_refutes_cannot :
    ∃ human holds : Bool → Prop, (∀ b, human b → holds b) ∧ ¬ human false ∧ ∀ b, holds b :=
  ⟨fun b => b = true, fun _ => True, fun _ _ => trivial, Bool.false_ne_true, fun _ => trivial⟩

end Kant.K2
