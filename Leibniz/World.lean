import Leibniz.Mirror
import Leibniz.Best

/-! §49 to §60: how creatures act on one another, the best world, the mirrors. -/

namespace Leibniz

/-- §52: if one thing is more distinct than another in every respect, it is never
the passive one. -/
theorem mutuality_needs_neither_dominant :
    ∃ distinct : Bool → Bool → Nat, ∀ r, distinct false r < distinct true r :=
  ⟨fun m _ => cond m 1 0, fun _ => Nat.zero_lt_one⟩

/-- §54: a choice can have a ground that is not the amount of perfection. -/
theorem choice_needs_only_perfection :
    ∃ perfection other : Bool → Nat, perfection false < perfection true ∧ other true < other false :=
  ⟨fun w => cond w 1 0, fun w => cond w 0 1, by decide, by decide⟩

/-- §55 needs a best: among the numbers there is none. -/
theorem best_needs_maximum : ¬ ∃ w : Nat, Reason (fun a b => b < a) w := by
  intro ⟨w, h⟩
  have := h (w + 1) (by omega)
  omega

/-- §58: variety and order may pull apart. Then neither world has the most of
both. -/
theorem variety_and_order_needs_one_measure :
    ∃ variety order : Bool → Nat,
      ¬ ∃ w, ∀ v, variety v ≤ variety w ∧ order v ≤ order w := by
  refine ⟨fun w => cond w 1 0, fun w => cond w 0 1, fun ⟨w, h⟩ => ?_⟩
  cases w
  · exact absurd (h true).1 (by decide)
  · exact absurd (h false).2 (by decide)

/-- §59: that no one can show a harmony impossible does not show it actual. A
universe without it is possible too. -/
theorem harmony_not_proved :
    (∃ m : Monad Bool Bool Bool id id, FeelsAll (id : Bool → Bool) (id : Bool → Bool) ∧ ∀ x y, m.state x = m.state y → x = y) ∧
    ∃ m : Monad (Bool × Bool) Bool Bool id Prod.fst, ∃ x y, m.state x = m.state y ∧ x ≠ y := by
  refine ⟨⟨Monad.whole id id, fun x y h => ?_, fun _ _ h => h⟩, isolated_need_not_mirror⟩
  exact h 0

/-- §60: all may mirror the same whole and still differ in how. -/
theorem same_object_other_manner :
    ∃ f g : Bool → Bool, (∀ x y, f x = f y → x = y) ∧ (∀ x y, g x = g y → x = y) ∧ f ≠ g :=
  ⟨id, not, fun _ _ h => h, by decide, fun h => Bool.noConfusion (congrFun h true)⟩

/-- §51: closed things need not be alike to agree for ever. One goes round two
states and one counts on without end, and they always show the same. -/
theorem agreement_needs_no_likeness (n : Nat) :
    (iter (fun s => !s) n false : Bool) = decide ((iter (· + 1) n 0 : Nat) % 2 = 1) := by
  have flip : ∀ n (b : Bool) (k : Nat), b = decide (k % 2 = 1) →
      iter (fun s => !s) n b = decide ((iter (· + 1) n k : Nat) % 2 = 1) := by
    intro n
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih =>
      intro b k h
      refine ih (!b) (k + 1) ?_
      subst h
      by_cases c : k % 2 = 1
      · simp [c, show ¬ (k + 1) % 2 = 1 by omega]
      · simp [c, show (k + 1) % 2 = 1 by omega]
  exact flip n false 0 rfl

/-- §58: take any world that no other matches in both variety and order. Some
way of weighing the two, never preferring less of either, puts it alone at the
top. So which world is best is settled by the weighing. -/
theorem any_unmatched_world_best_by_some_measure {W : Type} (variety order : W → Nat) (w : W)
    (unmatched : ∀ v, v ≠ w → variety v < variety w ∨ order v < order w) :
    ∃ measure : Nat → Nat → Nat,
      (∀ a b c d, a ≤ c → b ≤ d → measure a b ≤ measure c d) ∧
      ∀ v, v ≠ w → measure (variety v) (order v) < measure (variety w) (order w) := by
  refine ⟨fun a b => if variety w ≤ a ∧ order w ≤ b then 1 else 0, fun a b c d h k => ?_,
    fun v ne => ?_⟩
  · dsimp only
    split
    · rw [ite_eq_left (by omega)]; exact Nat.le_refl 1
    · exact Nat.zero_le _
  · have := unmatched v ne
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left ⟨Nat.le_refl _, Nat.le_refl _⟩]
    exact Nat.zero_lt_one

end Leibniz
