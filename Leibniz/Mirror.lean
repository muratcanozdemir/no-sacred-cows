import Leibniz.Basic

/-! §7, §11, §56, §61: no windows, and each monad a mirror of the universe.

`W` is the states of the universe, `law` takes each to the next, and `seen` is
what shows at one place. A monad there has states `S`, its own law `inner`
(§11), and nothing coming in from outside (§7). -/

namespace Leibniz

structure Monad (W S O : Type) (law : W → W) (seen : W → O) where
  state : W → S
  inner : S → S
  shows : S → O
  keeps_step : ∀ w, state (law w) = inner (state w)
  faithful : ∀ w, shows (state w) = seen w

/-- §61: every difference anywhere in the universe sooner or later makes a
difference here. -/
def FeelsAll {W O : Type} (law : W → W) (seen : W → O) : Prop :=
  ∀ x y, (∀ n, seen (iter law n x) = seen (iter law n y)) → x = y

theorem Monad.follows {W S O : Type} {law : W → W} {seen : W → O}
    (m : Monad W S O law seen) (n : Nat) (w : W) :
    seen (iter law n w) = m.shows (iter m.inner n (m.state w)) := by
  induction n generalizing w with
  | zero => exact (m.faithful w).symm
  | succ n ih =>
    show seen (iter law n (law w)) = m.shows (iter m.inner n (m.inner (m.state w)))
    rw [ih, m.keeps_step]

/-- §56 and §60 from §7, §11 and §61: a windowless monad that keeps step with a
universe all of which it feels has a different state for every state of the
universe. It mirrors the whole. -/
theorem Monad.mirrors {W S O : Type} {law : W → W} {seen : W → O}
    (m : Monad W S O law seen) (all : FeelsAll law seen) :
    ∀ x y, m.state x = m.state y → x = y := by
  intro x y h
  apply all
  intro n
  rw [m.follows n x, m.follows n y, h]

/-- Such monads exist for any universe whatever: give each the whole state and
the whole law. No window is needed for any pattern of dependence. -/
def Monad.whole {W O : Type} (law : W → W) (seen : W → O) : Monad W W O law seen :=
  ⟨id, law, seen, fun _ => rfl, fun _ => rfl⟩

/-- §61 is needed: in a universe of two places that do not affect each other, a
monad need mirror only its own. -/
theorem isolated_need_not_mirror :
    ∃ m : Monad (Bool × Bool) Bool Bool id Prod.fst,
      ∃ x y, m.state x = m.state y ∧ x ≠ y :=
  ⟨⟨Prod.fst, id, id, fun _ => rfl, fun _ => rfl⟩,
    (true, true), (true, false), rfl, by decide⟩

end Leibniz
