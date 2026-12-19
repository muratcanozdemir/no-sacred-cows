import Leibniz.Simples
import Leibniz.Indiscernible
import Leibniz.Mirror

/-! §1 to §30: simple substances, their changes, souls and minds. -/

namespace Leibniz

/-- §2 cannot do without an end: compounds all the way down, and no simple. -/
theorem simples_not_without_end :
    ∃ Part : List Bool → List Bool → Prop, (∀ x, ∃ y, Part y x) ∧ ¬ ∃ s, Simple Part s :=
  ⟨Half, fun x => ⟨true :: x, true, rfl⟩, fun ⟨s, h⟩ => endless_division s h⟩

/-- A portion of matter, named by the halvings that lead to it, or a unit, named
by the endless row of halvings it lies under. -/
abbrev Thing := List Bool ⊕ (Nat → Bool)

def PartOf : Thing → Thing → Prop
  | .inl y, .inl x => Half y x
  | _, _ => False

/-- A portion borrows its reality from the units under it. -/
def Borrows : Thing → Thing → Prop
  | .inr s, .inl p => ∀ i, i < p.length → p.reverse[i]? = some (s i)
  | _, _ => False

/-- What Leibniz tells De Volder is consistent: every portion rests on units,
borrowing ends, division never does, and no unit is a part of anything. -/
theorem units_without_last_part :
    WellFounded Borrows ∧ (∀ p, ∃ u, Borrows u (.inl p)) ∧
      (∀ p : List Bool, ∃ q, PartOf q (.inl p)) ∧ ∀ s x, ¬ PartOf (.inr s) x := by
  have unit : ∀ s, Acc Borrows (.inr s) :=
    fun s => ⟨_, fun y h => by cases y <;> exact h.elim⟩
  refine ⟨⟨fun x => ?_⟩, fun p => ?_, fun p => ⟨.inl (true :: p), true, rfl⟩, ?_⟩
  · cases x with
    | inr s => exact unit s
    | inl p =>
      refine ⟨_, fun y h => ?_⟩
      cases y with
      | inr s => exact unit s
      | inl q => exact h.elim
  · refine ⟨.inr (fun i => (p.reverse[i]?).getD false), fun i h => ?_⟩
    have h' : i < p.reverse.length := by simpa using h
    simp [List.getElem?_eq_getElem h']
  · intro s x h
    cases x <;> exact h

/-- §3: that the partless has no size is not logic. An atom may be big. -/
theorem extension_needs_parts :
    ∃ (T : Type) (Part : T → T → Prop) (size : T → Nat) (a : T), Simple Part a ∧ 0 < size a :=
  ⟨Unit, fun _ _ => False, fun _ => 2, (), fun _ h => h, by decide⟩

/-- §4 and §5: if nature only rearranges, what was there is there still and
nothing new is. -/
theorem rearranging_keeps {M : Type} {before after : List M} (h : before.Perm after) (m : M) :
    m ∈ before ↔ m ∈ after :=
  h.mem_iff

/-- That nature only rearranges is what carries it. -/
theorem lasting_needs_only_rearrangement :
    ∃ (law : List Unit → List Unit) (w : List Unit), () ∈ w ∧ () ∉ law w :=
  ⟨fun _ => [], [()], by simp, by simp⟩

/-- §6: a thing without parts has nothing to come or go by but itself. -/
theorem simple_all_at_once {T : Type} {Part : T → T → Prop} {s x : T}
    (hx : Simple Part x) (h : Within Part s x) : s = x := by
  cases h with
  | refl => rfl
  | step _ p => exact absurd p (hx _)

/-- §7: nothing in a partless thing can be moved about, yet its quality can
still be set from outside. -/
theorem windowless_needs_more :
    ∃ step : Bool × Bool → Bool × Bool, ∀ w, (step w).2 = w.1 :=
  ⟨fun w => (w.1, w.1), fun _ => rfl⟩

/-- §8: in a full world, units without qualities could be moved about without
any difference. -/
theorem no_quality_no_change {M P Q : Type} (quality : M → Q) (same : ∀ a b, quality a = quality b)
    (before after : P → M) : (fun p => quality (before p)) = fun p => quality (after p) :=
  funext fun _ => same _ _

/-- §9 does not follow from §8: the qualities may differ enough for change to
show, and two units still be alike. -/
theorem indiscernibles_not_from_change :
    ∃ quality : Fin 3 → Bool, (∃ a b, quality a ≠ quality b) ∧ ∃ a b, a ≠ b ∧ quality a = quality b :=
  ⟨fun i => i == 0, ⟨0, 1, by decide⟩, ⟨1, 2, by decide, by decide⟩⟩

/-- §11: if nothing outside makes a difference to what comes next, there is a law
of the thing's own. -/
theorem inner_law_of_no_influence {S E : Type} [Inhabited E] (next : S → E → S)
    (closed : ∀ s e e', next s e = next s e') : ∃ inner : S → S, ∀ s e, next s e = inner s :=
  ⟨fun s => next s default, fun s e => closed s e default⟩

/-- §13: if a change keeps one thing and alters another, there are two things. -/
theorem two_aspects {S A : Type} (f g : S → A) {a b : S} (kept : f a = f b) (changed : g a ≠ g b) :
    f ≠ g :=
  fun h => changed (h ▸ kept)

/-- Gradual is not enough for that: one quantity, rising by the least step, keeps
nothing. -/
theorem multiplicity_needs_something_kept :
    ∃ step : Nat → Nat, (∀ n, step n = n + 1) ∧ ∀ n, step n ≠ n :=
  ⟨(· + 1), fun _ => rfl, fun n => Nat.succ_ne_self n⟩

/-- §16: from our own case to every monad, if all are alike in this. -/
theorem from_one_to_all {M : Type} {manifold : M → Prop} {me : M} (mine : manifold me)
    (uniform : ∀ a b, manifold a → manifold b) : ∀ m, manifold m :=
  fun m => uniform me m mine

theorem from_one_needs_uniformity :
    ∃ (manifold : Bool → Prop) (me : Bool), manifold me ∧ ¬ ∀ m, manifold m :=
  ⟨(· = true), true, rfl, fun h => Bool.noConfusion (h false)⟩

/-- §17: what no part has, the whole cannot have, if wholes have only what their
parts have. -/
theorem mill {P : Type} (has : P → Prop) (whole : Prop) (only : whole → ∃ p, has p)
    (none : ∀ p, ¬ has p) : ¬ whole :=
  fun h => (only h).elim none

/-- But an arrangement can have what no part has: two wheels, neither turned
against the other, together are. -/
theorem mill_needs_parts_only :
    ∃ (opposed : Bool → Bool → Prop) (a b : Bool), opposed a b ∧ ¬ opposed a a ∧ ¬ opposed b b :=
  ⟨(· ≠ ·), true, false, by decide, fun h => h rfl, fun h => h rfl⟩

/-- §20 with §22: two states that later behave differently were different all
along, however alike they seemed. -/
theorem differed_before {S O : Type} (law : S → S) (shows : S → O) {a b : S} (n : Nat)
    (later : shows (iter law n a) ≠ shows (iter law n b)) : a ≠ b :=
  fun h => later (h ▸ rfl)

/-- §21: a lasting thing is always in some state, and if every state of it is a
perception it always perceives. -/
theorem always_perceiving {S : Type} (state : Nat → S) (perceives : S → Prop)
    (every : ∀ s, perceives s) : ∀ t, perceives (state t) :=
  fun _ => every _

/-- §22: no windows does not by itself make the future follow from the present. -/
theorem future_needs_one_successor :
    ∃ step : Unit → Bool → Prop, step () true ∧ step () false :=
  ⟨fun _ _ => True, trivial, trivial⟩

/-- §23: if a perception comes only from a perception, one now means one all the
way back. -/
theorem perceived_before {S : Type} (law : S → S) (P : S → Prop) (only : ∀ s, P (law s) → P s)
    (n : Nat) (s : S) (now : P (iter law n s)) : P s := by
  induction n generalizing s with
  | zero => exact now
  | succ n ih => exact only s (ih (law s) now)

/-- §24: with nothing ever marked, never anything but stupor. -/
theorem always_stupor {S : Type} (state : Nat → S) (marked : S → Prop)
    (nothing : ∀ t, ¬ marked (state t)) : ¬ ∃ t, marked (state t) :=
  fun ⟨t, h⟩ => nothing t h

/-- §26 to §28: any past whatever goes with either tomorrow, so memory of it
gives no reason. -/
theorem memory_not_enough (past : Nat → Bool) (today : Nat) :
    ∃ a b : Nat → Bool, (∀ t < today, a t = past t ∧ b t = past t) ∧ a today ≠ b today := by
  refine ⟨fun t => if t < today then past t else true,
    fun t => if t < today then past t else false, fun t h => by simp [h], by simp⟩

/-- Whether an odd number of the wheels are turned. -/
def odd : List Bool → Bool
  | [] => false
  | b :: l => b != odd l

/-- §17, in any mill however large: turn any one wheel, leaving every other as it
was, and what the whole does changes. So no collection of parts that leaves one
out settles it. -/
theorem every_wheel_counts (before after : List Bool) (wheel : Bool) :
    odd (before ++ wheel :: after) ≠ odd (before ++ (!wheel) :: after) := by
  induction before with
  | nil => simp only [List.nil_append, odd]; cases wheel <;> cases odd after <;> decide
  | cons b l ih =>
    simp only [List.cons_append, odd]
    revert ih
    cases b <;> cases odd (l ++ wheel :: after) <;> cases odd (l ++ (!wheel) :: after) <;> decide

/-- The first `n` days of a course that does the opposite of what is expected. -/
def contrary (expect : List Bool → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => contrary expect n ++ [!(expect (contrary expect n))]

/-- §26 to §28: whatever rule memory follows, there is a course of events on
which it is wrong every day. -/
theorem every_expectation_can_fail (expect : List Bool → Bool) :
    ∃ course : Nat → Bool, ∀ t, course t ≠ expect ((List.range t).map course) := by
  let course := fun t => !(expect (contrary expect t))
  have past : ∀ t, (List.range t).map course = contrary expect t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [List.range_succ, contrary, ih, course]
  refine ⟨course, fun t => ?_⟩
  rw [past]
  simp only [course]
  cases expect (contrary expect t) <;> decide

end Leibniz
