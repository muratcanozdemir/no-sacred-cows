/-! What the bare universality of a reason permits.

`R a b`: agent `a` has a reason to care for agent `b`. A reason of universal form
favours no one by name, so it is unchanged when any two agents swap places. -/

namespace Kant.Reasons

variable {A : Type} [DecidableEq A]

def swap (x y a : A) : A := if a = x then y else if a = y then x else a

theorem swap_swap (x y a : A) : swap x y (swap x y a) = a := by
  unfold swap
  by_cases h₁ : a = x
  · by_cases h₂ : y = x <;> simp [h₁, h₂]
  · by_cases h₂ : a = y
    · simp [h₂]
    · simp [h₁, h₂]

theorem swap_injective (x y : A) {a b : A} (h : swap x y a = swap x y b) : a = b := by
  have := congrArg (swap x y) h
  rwa [swap_swap, swap_swap] at this

theorem swap_left (x y : A) : swap x y x = y := by simp [swap]

theorem swap_other {x y a : A} (h₁ : a ≠ x) (h₂ : a ≠ y) : swap x y a = a := by
  simp [swap, h₁, h₂]

def Universal (R : A → A → Prop) : Prop := ∀ x y a b, R a b → R (swap x y a) (swap x y b)

/-- Any two agents stand alike to themselves. -/
theorem self_alike {R : A → A → Prop} (u : Universal R) (a c : A) : R a a ↔ R c c := by
  have step : ∀ a c : A, R a a → R c c := fun a c h => by
    have := u a c a a h
    rwa [swap_left] at this
  exact ⟨step a c, step c a⟩

/-- Any two pairs of different agents stand alike. -/
theorem others_alike {R : A → A → Prop} (u : Universal R) {a b c d : A}
    (ab : a ≠ b) (cd : c ≠ d) (h : R a b) : R c d := by
  have first := u a c a b h
  rw [swap_left] at first
  have ne : c ≠ swap a c b := fun e =>
    ab (swap_injective a c (by rw [swap_left]; exact e))
  have second := u (swap a c b) d c (swap a c b) first
  rwa [swap_left, swap_other ne cd] at second

/-- The classification: a universal reason is settled by two questions, whether
one has it toward oneself and whether toward others. So there are four: toward no
one, toward oneself only, toward others only, toward all. -/
theorem four_kinds {R : A → A → Prop} (u : Universal R) :
    ∃ self others : Prop, ∀ a b, R a b ↔ (a = b ∧ self) ∨ (a ≠ b ∧ others) := by
  refine ⟨∃ a, R a a, ∃ a b, a ≠ b ∧ R a b, fun a b => ?_⟩
  by_cases e : a = b
  · subst e
    exact ⟨fun h => .inl ⟨rfl, a, h⟩, fun h => h.elim
      (fun ⟨_, c, hc⟩ => (self_alike u c a).1 hc) (fun h => absurd rfl h.1)⟩
  · exact ⟨fun h => .inr ⟨e, a, b, e, h⟩, fun h => h.elim
      (fun h => absurd h.1 e) (fun ⟨_, _, _, ne, hr⟩ => others_alike u ne e hr)⟩

/-- Grant that each has reason to care for themself. Universality then leaves
exactly two options: each for themself, or each for all. -/
theorem egoism_or_all {R : A → A → Prop} (u : Universal R) (own : ∀ a, R a a) :
    (∀ a b, R a b ↔ a = b) ∨ (∀ a b, R a b) := by
  by_cases h : ∃ a b, a ≠ b ∧ R a b
  · obtain ⟨c, d, cd, hr⟩ := h
    refine .inr fun a b => ?_
    by_cases e : a = b
    · exact e ▸ own a
    · exact others_alike u cd e hr
  · exact .inl fun a b => ⟨fun r => Classical.byContradiction fun ne => h ⟨a, b, ne, r⟩,
      fun e => e ▸ own a⟩

/-- Egoism is of perfectly universal form. -/
theorem egoism_refutes_impartiality :
    Universal (fun a b : Bool => a = b) ∧ (∀ a : Bool, a = a) ∧ ¬ ∀ a b : Bool, a = b :=
  ⟨fun _ _ _ _ h => by rw [h], fun _ => rfl, fun h => Bool.false_ne_true (h false true)⟩

/-- What has to be added is small and exact: one case of one caring for another. -/
theorem all_needs_one_other {R : A → A → Prop} (u : Universal R) (own : ∀ a, R a a)
    (c d : A) (cd : c ≠ d) (one : R c d) : ∀ a b, R a b :=
  (egoism_or_all u own).elim (fun h => absurd ((h c d).1 one) cd) id

end Kant.Reasons
