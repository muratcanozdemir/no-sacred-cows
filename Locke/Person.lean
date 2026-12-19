import Locke.Individuation

/-! §11-23 and §25-27: personal identity and consciousness.

The points are stages: a person at a time. `C x y` says that `x` is conscious, as
its own, of what `y` thought or did. Whether that is memory is left open. -/

namespace Locke
variable {α : Type} (C : α → α → Prop)

/-- "Whatever has the consciousness of present and past actions, is the same
person to whom they both belong" (§18). -/
def Sufficient (P : α → α → Prop) : Prop := ∀ x y, C x y → P x y

/-- "Nothing but consciousness can unite remote existences" (§25), read pair by
pair. -/
def Necessary (P : α → α → Prop) : Prop := ∀ x y, P x y → x = y ∨ C x y ∨ C y x

/-- The pairs consciousness joins directly. -/
def Direct (x y : α) : Prop := x = y ∨ C x y ∨ C y x

/-- Joined by a chain of consciousness, in either direction. -/
inductive Chain : α → α → Prop
  | refl (x) : Chain x x
  | step {x y z} : Chain x y → C y z ∨ C z y → Chain x z

theorem Chain.trans {x y z : α} (a : Chain C x y) (b : Chain C y z) :
    Chain C x z := by
  induction b with
  | refl => exact a
  | step _ s ih => exact .step ih s

theorem Chain.symm {x y : α} (a : Chain C x y) : Chain C y x := by
  induction a with
  | refl => exact .refl _
  | step _ s ih => exact Chain.trans C (.step (.refl _) s.symm) ih

theorem chain_equivalence : Equivalence (Chain C) :=
  ⟨.refl, Chain.symm C, Chain.trans C⟩

theorem chain_sufficient : Sufficient C (Chain C) :=
  fun x _ c => .step (.refl x) (.inl c)

/-- Whatever identity is, if consciousness suffices for it, chains do too. -/
theorem chain_least {P : α → α → Prop} (e : Equivalence P) (s : Sufficient C P)
    {x y : α} (c : Chain C x y) : P x y := by
  induction c with
  | refl => exact e.refl _
  | step _ h ih =>
    exact e.trans ih (h.elim (s _ _) (fun c => e.symm (s _ _ c)))

/-- **The exact condition.** Consciousness can be both sufficient and necessary
for an identity just when direct consciousness is already transitive. -/
theorem criterion_iff_transitive :
    (∃ P, Equivalence P ∧ Sufficient C P ∧ Necessary C P) ↔
      ∀ x y z, Direct C x y → Direct C y z → Direct C x z := by
  constructor
  · intro ⟨P, e, s, n⟩ x y z a b
    have up : ∀ u v, Direct C u v → P u v := by
      intro u v d
      rcases d with h | h | h
      · exact h ▸ e.refl u
      · exact s _ _ h
      · exact e.symm (s _ _ h)
    exact n _ _ (e.trans (up _ _ a) (up _ _ b))
  · intro t
    refine ⟨Direct C, ⟨fun x => .inl rfl, ?_, fun a b => t _ _ _ a b⟩,
      fun _ _ c => .inr (.inl c), fun _ _ d => d⟩
    intro x y d
    rcases d with h | h | h
    · exact .inl h.symm
    · exact .inr (.inr h)
    · exact .inr (.inl h)

/-! ### Sufficient only -/

/-- On sufficiency alone, everyone being one person satisfies the account. So it
never yields that two are distinct: not Nestor and the man with his soul (§16),
nor the day-man and the night-man (§25). -/
theorem separation_needs_more (x y : α) :
    ∃ P, Equivalence P ∧ Sufficient C P ∧ P x y :=
  ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
    fun _ _ _ => trivial, trivial⟩

/-! ### Chains -/

/-- Sufficiency, with "nothing but chains of consciousness" for necessity, fixes
the identity completely. -/
theorem chain_criterion_unique {P : α → α → Prop} (e : Equivalence P)
    (s : Sufficient C P) (n : ∀ x y, P x y → Chain C x y) (x y : α) :
    P x y ↔ Chain C x y :=
  ⟨n x y, chain_least C e s⟩

/-- Where no consciousness crosses a line, no chain does: the day-man and the
night-man are two. -/
theorem separate_streams_two_persons {β : Type} (stream : α → β)
    (within : ∀ x y, C x y → stream x = stream y) {x y : α}
    (d : stream x ≠ stream y) : ¬ Chain C x y := by
  intro c
  apply d
  clear d
  induction c with
  | refl => rfl
  | step _ h ih =>
    exact ih.trans (h.elim (within _ _) (fun c => (within _ _ c).symm))

/-! ### The day-man's days (§25 against §1) -/

/-- If a person is there just when its consciousness is, and consciousness
takes turns, the person begins twice; so it is not unbroken, and §1's "one thing
cannot have two beginnings" does not hold of it. -/
theorem intermittent_person_not_unbroken {Thing Kind Place : Type}
    (h : History Thing Kind Place) {x : Thing}
    (d0 : h.Exists' x 0) (n1 : ¬ h.Exists' x 1) (d2 : h.Exists' x 2) :
    h.Begins x 0 ∧ h.Begins x 2 ∧ ¬ h.Unbroken x := by
  refine ⟨⟨d0, by omega⟩, ⟨d2, fun s hs => ?_⟩,
    fun u => n1 (u 0 1 2 (by omega) (by omega) d0 d2)⟩
  have : s = 1 := by omega
  exact this ▸ n1

/-! ### Two substances, one person, and the reverse (§14-16) -/

/-- Person and soul are independent: one chain may run through two souls, and
one soul may carry two unjoined chains. Stage 0 recalls nothing; stage 1 recalls
stage 0 from another soul; stage 2 shares stage 0's soul and recalls nothing. -/
theorem persons_and_souls_cross :
    let C : Fin 3 → Fin 3 → Prop := fun x y => x = 1 ∧ y = 0
    let soul : Fin 3 → Bool := fun x => x != 1
    (Chain C 1 0 ∧ soul 1 ≠ soul 0) ∧ (¬ Chain C 2 0 ∧ soul 2 = soul 0) := by
  intro C soul
  refine ⟨⟨chain_sufficient C 1 0 ⟨rfl, rfl⟩, by decide⟩, ?_, by decide⟩
  refine separate_streams_two_persons C (fun x => decide (x = 2)) ?_ (by decide)
  intro x y ⟨hx, hy⟩
  subst hx hy
  decide

end Locke
