import Leibniz.Analysis
import Leibniz.Possible

/-! §31 to §48: the two principles, and God. -/

namespace Leibniz

/-- §33: the endless account of contingency needs predicates no finite part
settles. A predicate about one constituent is proved in finitely many steps. -/
theorem contingency_needs_endless_predicate :
    ∃ (P : Concept → Prop) (c : Concept), P c ∧ FiniteProof P c :=
  ⟨fun d => d 0 = true, fun _ => true, rfl, ⟨1, fun _ h => h 0 (by omega)⟩⟩

/-- §35: an identity cannot be denied. -/
theorem identity_undeniable (P : Prop) : ¬ ¬ (P → P) :=
  fun h => h id

/-- §37: every state may have its reason in the one before, for ever back, and
this not say why the history is this one. Two histories obey the same law and
differ. -/
theorem series_not_fixed_by_members :
    ∃ h k : Int → Int, (∀ t, h (t + 1) = h t + 1) ∧ (∀ t, k (t + 1) = k t + 1) ∧ ∀ t, h t ≠ k t :=
  ⟨id, (· + 1), fun _ => rfl, fun _ => rfl, fun t => by show t ≠ t + 1; omega⟩

/-- §38: what a necessary reason necessitates is necessary. So if God's existence
is necessary and is sufficient for the world, nothing is contingent. -/
theorem necessary_reason_refutes_contingency {W : Type} (reason fact : W → Prop)
    (necessary : ∀ w, reason w) (sufficient : ∀ w, reason w → fact w) : ∀ w, fact w :=
  fun w => sufficient w (necessary w)

/-- The repair: a necessary being that chooses, where the choice is not fixed by
its existence. -/
theorem choosing_reason_not_necessitating :
    ∃ reason fact : Bool → Prop, (∀ w, reason w) ∧ fact true ∧ ¬ fact false :=
  ⟨fun _ => True, (· = true), fun _ => trivial, rfl, Bool.noConfusion⟩

/-- §39: that one sufficient ground would do does not show there is only one. -/
theorem unity_needs_more_than_sufficiency :
    ∃ ground : Bool → Unit → Prop, (∀ x, ground true x) ∧ (∀ x, ground false x) ∧ true ≠ false :=
  ⟨fun _ _ => True, fun _ => trivial, fun _ => trivial, by decide⟩

/-- §40: with nothing outside to limit it, a being may still be limited. -/
theorem outside_not_enough :
    ∃ (limits : Unit → Unit → Prop) (reality : Unit → Nat),
      (∀ x, ¬ limits x ()) ∧ ∃ more, reality () < more :=
  ⟨fun _ _ => False, fun _ => 1, fun _ h => h, 2, by decide⟩

/-- §41: with no bound, more than any amount. -/
theorem unbounded_exceeds (has : Nat → Prop) (nobound : ∀ n, ∃ m, n < m ∧ has m) (n : Nat) :
    ∃ m, has m ∧ n < m :=
  let ⟨m, h, k⟩ := nobound n
  ⟨m, k, h⟩

/-- §42: a creature is what differs from God in having limits. -/
theorem creatures_limited {B : Type} (limited : B → Prop) (god b : B)
    (differs : ∀ x, x ≠ god ↔ limited x) (creature : b ≠ god) : limited b :=
  (differs b).1 creature

/-- §43 and §44: a necessary truth holds where there is nothing at all, so that
it needs an existing ground is a further premise. -/
theorem truths_not_grounded_in_beings :
    ∃ (beingIn : Bool → Unit → Prop) (truth : Bool → Prop),
      (∀ w, truth w) ∧ ∃ w, ¬ ∃ b, beingIn w b :=
  ⟨fun w _ => w = true, fun _ => True, fun _ => trivial, false, fun ⟨_, h⟩ => Bool.noConfusion h⟩

/-- §45: if a being that exists exists necessarily, and possibility goes both
ways, a possible one exists. -/
theorem exists_if_possible {W : Type} (R : W → W → Prop) (back : ∀ a b, R a b → R b a)
    (God : W → Prop) (necessary : ∀ w, God w → ∀ v, R w v → God v)
    (actual : W) (possible : ∃ w, R actual w ∧ God w) : God actual :=
  let ⟨w, r, g⟩ := possible
  necessary w g actual (back _ _ r)

theorem ontological_needs_symmetry :
    ∃ (R : Bool → Bool → Prop) (God : Bool → Prop),
      (∀ w, God w → ∀ v, R w v → God v) ∧ (∃ w, R false w ∧ God w) ∧ ¬ God false := by
  refine ⟨fun _ b => b = true, (· = true), fun _ _ _ h => h, ⟨true, rfl, rfl⟩, Bool.noConfusion⟩

/-- §45 again, from what exists: a contingent thing, and a final reason for it in
a necessary one. -/
theorem from_contingent {B : Type} (contingent : B → Prop) (ground : B → B → Prop)
    (some : ∃ x, contingent x) (reason : ∀ x, contingent x → ∃ g, ground g x ∧ ¬ contingent g) :
    ∃ g, ¬ contingent g :=
  let ⟨x, h⟩ := some
  let ⟨g, _, n⟩ := reason x h
  ⟨g, n⟩

/-- §46: what holds however one chooses does not depend on the choice. -/
theorem not_by_will {C : Type} (truth : C → Prop) (necessary : ∀ c, truth c) (a b : C) :
    truth a ↔ truth b :=
  ⟨fun _ => necessary b, fun _ => necessary a⟩

/-- §37: under a law that never merges two states, two histories obeying it
differ at every time or at none. Explaining each state by the one before never
reaches the question which history there is. -/
theorem histories_differ_nowhere_or_everywhere {S : Type} (law : S → S)
    (keeps : ∀ a b, law a = law b → a = b) (h k : Int → S)
    (hh : ∀ t, h (t + 1) = law (h t)) (hk : ∀ t, k (t + 1) = law (k t))
    (t : Int) (same : h t = k t) : ∀ u, h u = k u := by
  have up : ∀ n : Nat, h (t + n) = k (t + n) := by
    intro n
    induction n with
    | zero => simpa using same
    | succ n ih =>
      rw [show t + ((n + 1 : Nat) : Int) = t + n + 1 by omega, hh, hk, ih]
  have down : ∀ n : Nat, h (t - n) = k (t - n) := by
    intro n
    induction n with
    | zero => simpa using same
    | succ n ih =>
      apply keeps
      rw [← hh, ← hk, show t - ((n + 1 : Nat) : Int) + 1 = t - n by omega, ih]
  intro u
  by_cases c : t ≤ u
  · have := up (u - t).toNat
    rwa [show t + ((u - t).toNat : Int) = u by omega] at this
  · have := down (t - u).toNat
    rwa [show t - ((t - u).toNat : Int) = u by omega] at this

/-- §38: a chain of sufficient reasons of any finite length that begins in
something necessary passes necessity all the way down. -/
theorem collapse_down_any_chain {W : Type} (fact : Nat → W → Prop)
    (sufficient : ∀ n w, fact (n + 1) w → fact n w) (n : Nat) (top : ∀ w, fact n w) :
    ∀ w, fact 0 w := by
  induction n with
  | zero => exact top
  | succ n ih => exact ih (fun w => sufficient n w (top w))

/-- A chain that never comes to such a beginning passes down nothing: every fact
has its sufficient reason in the next and every one is contingent. -/
theorem endless_reasons_need_no_necessity :
    ∃ fact : Nat → Bool → Prop,
      (∀ n w, fact (n + 1) w → fact n w) ∧ ∀ n, fact n true ∧ ¬ fact n false :=
  ⟨fun _ w => w = true, fun _ _ h => h, fun _ => ⟨rfl, Bool.noConfusion⟩⟩

/-- Leibniz's second way (GP IV 406). `through y x` says that `x` has its being
from `y`. If every being but `a` has its being from another that exists with it,
and no such line runs back for ever, then wherever anything exists `a` does. -/
theorem all_through_the_being_of_itself {B : Type} (through : B → B → Prop)
    (ends : WellFounded through) (here : B → Prop) (a : B)
    (borrowed : ∀ x, here x → x ≠ a → ∃ y, through y x ∧ here y) (x : B) (hx : here x) :
    here a := by
  induction x using ends.induction with
  | _ x ih =>
    by_cases e : x = a
    · exact e ▸ hx
    · obtain ⟨y, r, hy⟩ := borrowed x hx e
      exact ih y r hy

/-- So God's possibility need not be got from the perfections. If anything at all
could exist, the being of itself could, and then it exists, given that it cannot
exist in one possible world and be missing from another. -/
theorem necessary_being_from_any_possible {W B : Type} (through : B → B → Prop)
    (ends : WellFounded through) (exist : W → B → Prop) (a : B)
    (borrowed : ∀ w x, exist w x → x ≠ a → ∃ y, through y x ∧ exist w y)
    (essence : ∀ w, exist w a → ∀ v, exist v a)
    (something : ∃ w x, exist w x) : ∀ v, exist v a :=
  let ⟨w, x, h⟩ := something
  essence w (all_through_the_being_of_itself through ends (exist w) a (borrowed w) x h)

/-- That the line ends is needed: beings each from the next, for ever, and no
being of itself among them. -/
theorem second_way_needs_the_line_to_end :
    ∃ through : Nat → Nat → Prop,
      (∀ x, x ≠ 0 → ∃ y, through y x ∧ y ≠ 0) ∧ ¬ WellFounded through := by
  refine ⟨fun y x => y = x + 1, fun x _ => ⟨x + 1, rfl, by omega⟩, fun h => ?_⟩
  have none : ∀ x : Nat, False := fun x => by
    induction x using h.induction with
    | _ x ih => exact ih (x + 1) rfl
  exact none 0

end Leibniz
