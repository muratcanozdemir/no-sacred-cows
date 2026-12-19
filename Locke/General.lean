import Locke.Forensic

/-! The results about persons for *any* pattern of consciousness, not only the
officer's. -/

namespace Locke
variable {α : Type} (C : α → α → Prop)

def DirectTransitive : Prop :=
  ∀ x y z, Direct C x y → Direct C y z → Direct C x z

/-- Chains add nothing to direct consciousness exactly when it is transitive. -/
theorem chain_eq_direct_iff :
    (∀ x y, Chain C x y → Direct C x y) ↔ DirectTransitive C := by
  have up : ∀ x y, Direct C x y → Chain C x y := by
    intro x y d
    rcases d with h | h | h
    · exact h ▸ .refl x
    · exact .step (.refl x) (.inl h)
    · exact .step (.refl x) (.inr h)
  constructor
  · intro f x y z a b
    exact f _ _ (Chain.trans C (up _ _ a) (up _ _ b))
  · intro t x y c
    induction c with
    | refl => exact .inl rfl
    | step _ h ih => exact t _ _ _ ih (.inr h)

/-- **Counting persons.** Each stage can be assigned a person so that "same
person" is exactly direct consciousness, if and only if direct consciousness is
transitive. So a reading that drops transitivity has persons to count only where
it did not need to drop it. -/
theorem persons_countable_iff :
    (∃ (Person : Type) (f : α → Person), ∀ x y, f x = f y ↔ Direct C x y) ↔
      DirectTransitive C := by
  constructor
  · intro ⟨_, f, h⟩ x y z a b
    exact (h x z).1 (((h x y).2 a).trans ((h y z).2 b))
  · intro t
    have e : Equivalence (Direct C) := by
      refine ⟨fun x => .inl rfl, ?_, fun a b => t _ _ _ a b⟩
      intro x y d
      rcases d with h | h | h
      · exact .inl h.symm
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    let s : Setoid α := ⟨Direct C, e⟩
    exact ⟨Quotient s, Quotient.mk s, fun _ _ => ⟨Quotient.exact, fun h => Quotient.sound h⟩⟩

/-! ### What sufficiency settles -/

/-- **Everything that follows from sufficiency.** That two stages are one person
follows just when a chain joins them. That they are two never follows. -/
theorem sufficiency_settles_only_sameness (x y : α) :
    ((∀ P, Equivalence P → Sufficient C P → P x y) ↔ Chain C x y) ∧
      ¬ (∀ P, Equivalence P → Sufficient C P → ¬ P x y) :=
  ⟨⟨fun h => h _ (chain_equivalence C) (chain_sufficient C),
     fun c _ e s => chain_least C e s c⟩,
   fun h => h (fun _ _ => True)
     ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
     (fun _ _ _ => trivial) trivial⟩

/-- **When "two persons" can be said at all.** Some identity on which
consciousness suffices keeps two stages apart just when no chain joins them. -/
theorem two_persons_iff (x y : α) :
    (∃ P, Equivalence P ∧ Sufficient C P ∧ ¬ P x y) ↔ ¬ Chain C x y :=
  ⟨fun ⟨_, e, s, n⟩ c => n (chain_least C e s c),
   fun n => ⟨Chain C, chain_equivalence C, chain_sufficient C, n⟩⟩

/-- **One shared recollection unites.** If two stages are each conscious of one
and the same past stage, they are one person, though neither is conscious of the
other. So the day-man and night-man of §25 are two only if they recall nothing
in common; and a madman who recalls anything the sober man recalls is, against
§22, the same person. -/
theorem shared_recollection_unites {P : α → α → Prop} (e : Equivalence P)
    (s : Sufficient C P) {a b o : α} (ha : C a o) (hb : C b o) : P a b :=
  e.trans (s _ _ ha) (e.symm (s _ _ hb))

/-! ### The four claims about persons and desert -/

/-- §18: accountable for all and only what the same person did. -/
def AllAndOnly (P A : α → α → Prop) : Prop := ∀ x y, A x y ↔ P x y

/-- §28: accountable only for what consciousness reaches. -/
def OnlyConscious (A : α → α → Prop) : Prop := ∀ x y, A x y → Direct C x y

/-- **All four together** (persons are things one counts, consciousness
suffices, §18, §28) are consistent exactly when direct consciousness is
transitive. -/
theorem four_claims_iff :
    (∃ P A, Equivalence P ∧ Sufficient C P ∧ AllAndOnly P A ∧ OnlyConscious C A) ↔
      DirectTransitive C := by
  constructor
  · intro ⟨P, A, e, s, all, only⟩
    exact (chain_eq_direct_iff C).1 fun x y c =>
      only _ _ ((all x y).2 (chain_least C e s c))
  · intro t
    exact ⟨Chain C, Chain C, chain_equivalence C, chain_sufficient C,
      fun _ _ => Iff.rfl, (chain_eq_direct_iff C).2 t⟩

/-- **And no three of them clash,** whatever consciousness is like. So each of
the four is needed for the contradiction, and giving up any one removes it. -/
theorem any_three_consistent :
    -- without "persons are things one counts"
    (∃ P A, Sufficient C P ∧ AllAndOnly P A ∧ OnlyConscious C A) ∧
    -- without sufficiency
    (∃ P A : α → α → Prop,
      Equivalence P ∧ AllAndOnly P A ∧ OnlyConscious C A) ∧
    -- without §18
    (∃ P A, Equivalence P ∧ Sufficient C P ∧ OnlyConscious C A ∧
      ∀ x y, A x y → P x y) ∧
    -- without §28
    (∃ P A, Equivalence P ∧ Sufficient C P ∧ AllAndOnly P A) := by
  refine ⟨⟨Direct C, Direct C, fun _ _ c => .inr (.inl c), fun _ _ => Iff.rfl,
      fun _ _ d => d⟩,
    ⟨Eq, Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, fun _ _ => Iff.rfl,
      fun _ _ h => .inl h⟩,
    ⟨Chain C, Direct C, chain_equivalence C, chain_sufficient C, fun _ _ d => d, ?_⟩,
    ⟨Chain C, Chain C, chain_equivalence C, chain_sufficient C, fun _ _ => Iff.rfl⟩⟩
  intro x y d
  rcases d with h | h | h
  · exact h ▸ .refl x
  · exact .step (.refl x) (.inl h)
  · exact .step (.refl x) (.inr h)

/-! ### How far person and desert can come apart -/

/-- Each day recalls the `k` days before it. -/
def span (k : Nat) (x y : Nat) : Prop := y < x ∧ x ≤ y + k

/-- With any memory at all, chains make one person of an endless life, while at
every distance beyond the span there is no direct consciousness. So on the chain
reading there is no bound to how much of what a person did is out of reach. -/
theorem chains_outrun_memory (k : Nat) (hk : 0 < k) :
    (∀ n, Chain (span k) n 0) ∧ ∀ n, k < n → ¬ Direct (span k) n 0 := by
  constructor
  · intro n
    induction n with
    | zero => exact .refl 0
    | succ n ih =>
      have s : span k (n + 1) n := ⟨by omega, by omega⟩
      exact Chain.trans _ (.step (.refl _) (.inl s)) ih
  · intro n h d
    rcases d with e | ⟨_, b⟩ | ⟨b, _⟩ <;> omega

/-! ### One place, one human -/

/-- **Duplication, exactly.** Some identity makes consciousness sufficient and
keeps each person in one place at a time, just when no chain joins two stages
that are apart at one time. -/
theorem one_place_iff {Place : Type} (time : α → Nat) (place : α → Place) :
    (∃ P, Equivalence P ∧ Sufficient C P ∧
        ∀ x y, P x y → time x = time y → place x = place y) ↔
      ∀ x y, Chain C x y → time x = time y → place x = place y :=
  ⟨fun ⟨_, e, s, one⟩ x y c => one x y (chain_least C e s c),
   fun one => ⟨Chain C, chain_equivalence C, chain_sufficient C, one⟩⟩

/-- **Strawson's bound, exactly.** Persons can keep inside one human being each,
with consciousness sufficient, just when consciousness never crosses from one
human to another. -/
theorem human_bound_iff {Human : Type} (human : α → Human) :
    (∃ P, Equivalence P ∧ Sufficient C P ∧ ∀ x y, P x y → human x = human y) ↔
      ∀ x y, C x y → human x = human y := by
  constructor
  · intro ⟨_, _, s, b⟩ x y c
    exact b _ _ (s _ _ c)
  · intro h
    refine ⟨fun x y => human x = human y, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩,
      h, fun _ _ e => e⟩

end Locke
