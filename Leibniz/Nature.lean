import Leibniz.Mirror
import Leibniz.Simples

/-! §61 to §90: bodies, living things, soul and body, nature and grace. -/

namespace Leibniz

/-- §61: every change anywhere reaching here is not enough to read it off here.
Two motions that add up the same cannot be told apart, though each alone is
felt. -/
theorem reading_all_needs_no_cancelling :
    ∃ felt : Nat × Nat → Nat,
      (∀ x y, felt (x + 1, y) ≠ felt (x, y)) ∧ (∀ x y, felt (x, y + 1) ≠ felt (x, y)) ∧
      ∃ a b, a ≠ b ∧ felt a = felt b := by
  refine ⟨fun w => w.1 + w.2, fun x y => by simp, fun x y => by simp, (1, 0), (0, 1), ?_, rfl⟩
  decide

/-- Nor need an effect passed on by contact reach everywhere: halved at each body
and counted in whole units, it dies. -/
theorem effect_need_not_reach : ∃ strength : Nat → Nat, strength 0 = 8 ∧ strength 4 = 0 :=
  ⟨fun d => 8 / 2 ^ d, by decide, by decide⟩

/-- §62: what mirrors a body that mirrors the universe mirrors the universe. -/
theorem through_body {U B S : Type} (body : U → B) (soul : B → S)
    (hb : ∀ x y, body x = body y → x = y) (hs : ∀ x y, soul x = soul y → x = y) :
    ∀ x y, soul (body x) = soul (body y) → x = y :=
  fun x y h => hb x y (hs _ _ h)

/-- §63: a faithful mirror need not keep the order of what it mirrors. -/
theorem order_needs_more_than_faithfulness :
    ∃ f : Fin 3 → Fin 3, (∀ x y, f x = f y → x = y) ∧ (0 : Fin 3) < 1 ∧ f 1 < f 0 :=
  ⟨fun x => if x = 0 then 1 else if x = 1 then 0 else 2, by decide, by decide, by decide⟩

/-- Among the first `k` values, endlessly many arguments must share one. -/
theorem pigeons : ∀ (k : Nat) (f : Nat → Nat), (∀ n, f n < k) → ∃ i j, i ≠ j ∧ f i = f j := by
  intro k
  induction k with
  | zero => exact fun f h => absurd (h 0) (Nat.not_lt_zero _)
  | succ k ih =>
    intro f h
    by_cases top : ∃ i, f i = k
    · obtain ⟨i, hi⟩ := top
      by_cases two : ∃ j, j ≠ i ∧ f j = k
      · obtain ⟨j, ne, hj⟩ := two
        exact ⟨j, i, ne, by rw [hj, hi]⟩
      · have skip : ∀ n, (if n < i then n else n + 1) ≠ i := fun n => by split <;> omega
        have low : ∀ n, f (if n < i then n else n + 1) < k := fun n => by
          have := h (if n < i then n else n + 1)
          have : f (if n < i then n else n + 1) ≠ k := fun e => two ⟨_, skip n, e⟩
          omega
        obtain ⟨a, b, ne, e⟩ := ih (fun n => f (if n < i then n else n + 1)) low
        exact ⟨_, _, fun c => ne (by split at c <;> split at c <;> omega), e⟩
    · refine ih f (fun n => ?_)
      have := h n
      have : f n ≠ k := fun e => top ⟨n, e⟩
      omega

/-- §65: a portion with only finitely many states cannot express a universe with
endlessly many. -/
theorem finite_portion_cannot_express (k : Nat) (express : Nat → Fin k) :
    ¬ ∀ x y, express x = express y → x = y := by
  intro inj
  obtain ⟨i, j, ne, e⟩ := pigeons k (fun n => (express n).val) (fun n => (express n).isLt)
  exact ne (inj i j (Fin.ext e))

/-- But the states need not be got from parts: one partless thing with endlessly
many states expresses it. -/
theorem expression_needs_no_parts :
    ∃ express : Nat → Nat, ∀ x y, express x = express y → x = y :=
  ⟨id, fun _ _ h => h⟩

/-- §66: endless division puts no living thing anywhere. -/
theorem life_needs_more_than_division :
    ∃ alive : List Bool → Prop, (∀ x, ∃ y, Half y x) ∧ ∀ x, ¬ alive x :=
  ⟨fun _ => False, fun x => ⟨true :: x, true, rfl⟩, fun _ h => h⟩

/-- §71: if every portion of matter sooner or later leaves, none is a soul's for
ever. -/
theorem no_matter_for_ever {P : Type} (body : Nat → P → Prop) (flux : ∀ p, ∃ t, ¬ body t p) :
    ¬ ∃ p, ∀ t, body t p :=
  fun ⟨p, h⟩ => (flux p).elim fun t n => n (h t)

/-- §77: a soul that lasts and is never without a body is never without an
animal. -/
theorem animal_lasts {P : Type} (soul : Nat → Prop) (body : Nat → P → Prop)
    (lasts : ∀ t, soul t) (never_bare : ∀ t, soul t → ∃ p, body t p) :
    ∀ t, soul t ∧ ∃ p, body t p :=
  fun t => ⟨lasts t, never_bare t (lasts t)⟩

/-- §78: two windowless things that each keep step with one universe, seen from
one place, agree for ever. -/
theorem agree_of_one_universe {W S T O : Type} {law : W → W} {seen : W → O}
    (soul : Monad W S O law seen) (body : Monad W T O law seen) (n : Nat) (w : W) :
    soul.shows (iter soul.inner n (soul.state w)) = body.shows (iter body.inner n (body.state w)) := by
  rw [← soul.follows, ← body.follows]

/-- §80: two equal bodies meeting head on may leave along either axis with the
same total force and the same total direction. The two laws do not say which. -/
theorem conservation_not_determination :
    ∃ a b c d : Int × Int,
      (a.1 + b.1 = c.1 + d.1 ∧ a.2 + b.2 = c.2 + d.2) ∧
      a.1 * a.1 + a.2 * a.2 + (b.1 * b.1 + b.2 * b.2) =
        c.1 * c.1 + c.2 * c.2 + (d.1 * d.1 + d.2 * d.2) ∧ a ≠ c :=
  ⟨(1, 0), (-1, 0), (0, 1), (0, -1), by decide, by decide, by decide⟩

/-- §81: a body that keeps to its own law goes as it would with no souls. -/
theorem as_if_no_souls {B S : Type} (law : B → B) (both : B × S → B × S)
    (own : ∀ w, (both w).1 = law w.1) (n : Nat) (w : B × S) : (iter both n w).1 = iter law n w.1 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact (ih (both w)).trans (by rw [own]; rfl)

/-- §85: the most perfect monarch has the most perfect state, if the state is as
good as its monarch. -/
theorem best_city {G : Type} (ruler state : G → Nat) (follows : ∀ a b, ruler a ≤ ruler b → state a ≤ state b)
    (god : G) (most : ∀ g, ruler g ≤ ruler god) : ∀ g, state g ≤ state god :=
  fun g => follows _ _ (most g)

/-- §89: a law of nature may allow no history at all in which every fault is paid
for. -/
theorem requital_needs_such_a_world :
    ∃ (law : Bool → Bool) (requited : Bool → Prop),
      (∃ s, requited s) ∧ ∀ start, ¬ ∀ n, requited (iter law n start) :=
  ⟨fun _ => false, (· = true), ⟨true, rfl⟩, fun _ h => Bool.noConfusion (h 1)⟩

/-- §90: the best whole need not be best for each. Here the second world is
better in sum and worse for the first person. -/
theorem best_whole_not_best_part :
    ∃ good : Bool → Fin 2 → Nat,
      good false 0 + good false 1 < good true 0 + good true 1 ∧ good true 0 < good false 0 :=
  ⟨fun w p => if w then (if p = 0 then 0 else 9) else (if p = 0 then 1 else 1), by decide, by decide⟩

/-- §65, with expression as Leibniz defines it to Arnauld, a constant and ruled
relation: here, that a part is expressed by a part. Then a body whose division
ends can express only what has a division that ends. -/
theorem expression_carries_division {U B : Type} (part : U → U → Prop) (small : B → B → Prop)
    (express : U → B) (ruled : ∀ y x, part y x → small (express y) (express x))
    (ends : WellFounded small) : WellFounded part :=
  Subrelation.wf (r := InvImage small express) (fun h => ruled _ _ h) (InvImage.wf express ends)

/-- So a body that so expresses endlessly divided matter is divided without
end. -/
theorem body_divided_without_end {B : Type} (small : B → B → Prop) (express : List Bool → B)
    (ruled : ∀ y x, Half y x → small (express y) (express x)) : ¬ WellFounded small := by
  intro ends
  have w := expression_carries_division Half small express ruled ends
  have none : ∀ x : List Bool, False := fun x => by
    induction x using w.induction with
    | _ x ih => exact ih (true :: x) ⟨true, rfl⟩
  exact none []

/-- §80: every direction of parting at the same speed keeps both totals, not only
the two shown above. -/
theorem any_parting_conserves (v u : Int × Int) (speed : u.1 * u.1 + u.2 * u.2 = v.1 * v.1 + v.2 * v.2) :
    (v.1 + -v.1 = u.1 + -u.1 ∧ v.2 + -v.2 = u.2 + -u.2) ∧
    v.1 * v.1 + v.2 * v.2 + ((-v.1) * (-v.1) + (-v.2) * (-v.2)) =
      u.1 * u.1 + u.2 * u.2 + ((-u.1) * (-u.1) + (-u.2) * (-u.2)) := by
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  simp only [Int.neg_mul_neg]
  omega

/-- §90: however great the loss to one, the world with it may still be the better
whole. -/
theorem best_whole_any_loss (loss : Nat) :
    ∃ good : Bool → Fin 2 → Nat,
      good false 0 + good false 1 < good true 0 + good true 1 ∧ good true 0 + loss = good false 0 := by
  refine ⟨fun w p => if w then (if p = 0 then 0 else loss + 1) else (if p = 0 then loss else 0), ?_, ?_⟩
  · simp
  · simp

end Leibniz
