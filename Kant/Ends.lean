import Kant.Basic

/-! The second Section, the formula of humanity. -/

namespace Kant.K2

variable {T : Type}

/-- Each conditional worth rests on the worth of something else. -/
structure Worth (T : Type) where
  has : T → Prop
  restsOn : T → T → Prop
  /-- what rests on something has worth only if that does -/
  inherited : ∀ x y, restsOn x y → has x → has y

def Absolute (w : Worth T) (x : T) : Prop := w.has x ∧ ∀ y, ¬ w.restsOn x y

/-- §II ¶86-87. If something has worth and chains of conditions end, something has
worth on no condition. -/
theorem a21 (w : Worth T) (ends : WellFounded fun y x => w.restsOn x y) (x : T) (h : w.has x) :
    ∃ z, Absolute w z := by
  induction x using ends.induction with
  | _ x ih =>
    by_cases c : ∃ y, w.restsOn x y
    · exact c.elim fun y r => ih y r (w.inherited _ _ r h)
    · exact ⟨x, h, fun y r => c ⟨y, r⟩⟩

/-- An endless chain of conditions gives worth to all and absolute worth to none. -/
theorem a21_needs_ending_chains :
    ∃ w : Worth Nat, (∀ n, w.has n) ∧ ¬ ∃ z, Absolute w z :=
  ⟨⟨fun _ => True, fun x y => y = x + 1, fun _ _ _ _ => trivial⟩, fun _ => trivial,
    fun ⟨z, _, h⟩ => h (z + 1) rfl⟩

/-- §II ¶87. If objects of inclination, inclinations themselves and things
without reason have only conditional worth, and these and persons are all there
is, what has absolute worth is a person. -/
theorem a22 (w : Worth T) (person object inclination thing : T → Prop)
    (all : ∀ x, person x ∨ object x ∨ inclination x ∨ thing x)
    (conditional : ∀ x, object x ∨ inclination x ∨ thing x → ∃ y, w.restsOn x y)
    (z : T) (h : Absolute w z) : person z := by
  rcases all z with p | c
  · exact p
  · exact (conditional z c).elim fun y r => absurd r (h.2 y)

/-- The list has to be complete: a good state of affairs, say, is none of the
four. -/
theorem a22_needs_exhaustive :
    ∃ (w : Worth Bool) (person : Bool → Prop) (z : Bool), Absolute w z ∧ ¬ person z :=
  ⟨⟨fun _ => True, fun _ _ => False, fun _ _ h => h.elim⟩, fun b => b = true, false,
    ⟨trivial, fun _ h => h⟩, Bool.false_ne_true⟩

/-- §II ¶88. Each being regards its own existence as an end. That does not make
any being an end for all. -/
theorem a23_refutes_step :
    ∃ values : Bool → Bool → Prop, (∀ x, values x x) ∧ ¬ ∀ x y, values x y :=
  ⟨fun x y => x = y, fun _ => rfl, fun h => Bool.false_ne_true (h false true)⟩

/-- It does if the ground on which each values itself is a reason, and a reason
for one is a reason for all. -/
theorem a23_needs_shared_reason {B G : Type} (values : B → B → Prop) (ground : G → B → Prop) (g : G)
    (own : ∀ x, values x x ∧ ground g x) (because : ∀ x, values x x → ground g x → ∀ y, ground g y → values y x) :
    ∀ x y, values x y :=
  fun x y => because y (own y).1 (own y).2 x (own x).2

/-- §II ¶90, suicide. To treat someone as a mere means is to use them for an end
they cannot share. If sharing an end needs one to be there when it is reached,
one destroyed to end their pain is used merely. -/
theorem a24 {P : Type} (usedFor shares survives mereMeans : P → Prop)
    (defn : ∀ p, usedFor p → ¬ shares p → mereMeans p) (sharing : ∀ p, shares p → survives p)
    (me : P) (used : usedFor me) (destroyed : ¬ survives me) : mereMeans me :=
  defn me used fun s => destroyed (sharing me s)

/-- One may share now an end that will be reached when one is gone, as in any
bequest. -/
theorem a24_needs_survival :
    ∃ shares survives : Unit → Prop, shares () ∧ ¬ survives () :=
  ⟨fun _ => True, fun _ => False, trivial, id⟩

/-- §II ¶91, the lying promise. If one can assent only to what one knows, and the
plan works only if the other does not know, the other cannot assent. -/
theorem a25 (knows assents works : Prop) (needsKnowledge : assents → knows)
    (needsIgnorance : works → ¬ knows) (h : works) : ¬ assents :=
  fun a => needsIgnorance h (needsKnowledge a)

/-- §II ¶91, note. "Do not do to others what you would not have done to you" asks
nothing of one who would forgo help in order to owe none. -/
theorem a26 {Act : Type} (mind : Act → Prop) (refuseHelp : Act) (consents : ¬ mind refuseHelp) :
    ∃ forbidden : Act → Prop, (∀ a, forbidden a ↔ mind a) ∧ ¬ forbidden refuseHelp :=
  ⟨mind, fun _ => Iff.rfl, consents⟩

/-- §II ¶92. The talents duty follows if to treat humanity as an end is also to
advance it. -/
theorem a27 {Act : Type} (permitted violates advances : Act → Prop)
    (both : ∀ a, permitted a → ¬ violates a ∧ advances a) (neglect : Act) (idle : ¬ advances neglect) :
    ¬ permitted neglect :=
  fun h => idle (both _ h).2

theorem a27_needs_advance :
    ∃ violates advances : Unit → Prop, ¬ violates () ∧ ¬ advances () :=
  ⟨fun _ => False, fun _ => False, id, id⟩

/-- §II ¶93. If the ends of one who is an end ought as far as possible to be my
ends, and an end of mine is what I further where I can, I ought to further
theirs. -/
theorem a28 {E : Type} (ought : Prop → Prop) (mono : ∀ p q : Prop, (p → q) → ought p → ought q)
    (theirs mine can further : E → Prop) (share : ∀ e, theirs e → can e → ought (mine e))
    (pursue : ∀ e, mine e → can e → further e) (e : E) (t : theirs e) (c : can e) :
    ought (further e) :=
  mono _ _ (fun m => pursue e m c) (share e t c)

/-- Respect that only forbids interference lets their end be none of mine. -/
theorem a28_needs_sharing :
    ∃ theirs mine can : Unit → Prop, theirs () ∧ can () ∧ ¬ mine () :=
  ⟨fun _ => True, fun _ => False, fun _ => True, trivial, trivial, id⟩

end Kant.K2
