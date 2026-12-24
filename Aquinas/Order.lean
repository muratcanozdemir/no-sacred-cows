import Aquinas.Basic

/-! # The fifth way in the *Contra Gentiles* (I.13), from governance

Latin: "Impossibile est aliqua contraria et dissonantia in unum ordinem concordare
semper vel pluries nisi alicuius gubernatione, ex qua omnibus et singulis tribuitur
ut ad certum finem tendant." (Isidore.co, Latin and English, read.) -/

namespace Aquinas

/-- Two contrary tendencies: one pushes up from below the mean, one pushes down from
above it. -/
def step (x : Nat) : Nat := if x < 5 then x + 1 else if 5 < x then x - 1 else x

/-- Apply the tendencies `t` times. -/
def run : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => run t (step x)

theorem fixed : step 5 = 5 := by simp [step]

theorem climbs : ∀ k x, x + k = 5 → run k x = 5 := by
  intro k
  induction k with
  | zero => intro x h; simp only [run]; omega
  | succ k ih =>
    intro x h
    simp only [run]
    have h1 : x < 5 := by omega
    have : step x = x + 1 := by simp [step, h1]
    rw [this]; exact ih _ (by omega)

theorem descends : ∀ k x, x = 5 + k → run k x = 5 := by
  intro k
  induction k with
  | zero => intro x h; simp only [run]; omega
  | succ k ih =>
    intro x h
    simp only [run]
    have h1 : ¬ x < 5 := by omega
    have h2 : 5 < x := by omega
    have : step x = x - 1 := by simp [step, h1, h2]
    rw [this]; exact ih _ (by omega)

/-- Whatever the start, contrary tendencies that no one directs settle into the same
order, always: the regularity "semper vel pluries" does not need an outside
governor if the tendencies themselves are what govern. -/
theorem order_without_governor_needs_governor : ∀ x, ∃ t, run t x = 5 := by
  intro x
  by_cases h : x ≤ 5
  · exact ⟨5 - x, climbs _ _ (by omega)⟩
  · exact ⟨x - 5, descends _ _ (by omega)⟩

end Aquinas
