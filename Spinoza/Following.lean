/-! P16, P21, P28: what "follows from God's nature" can mean. -/

namespace Spinoza

structure Production where
  Thing : Type
  god : Thing
  infinite : Thing → Prop
  /-- `produces C x`: the causes in C are jointly sufficient for x. -/
  produces : (Thing → Prop) → Thing → Prop

variable (P : Production)

/-- What follows from God in a derivation with no infinite regress. -/
inductive Follows : P.Thing → Prop
  | god : Follows P.god
  | step (C : P.Thing → Prop) (x : P.Thing) :
      P.produces C x → (∀ c, C c → Follows c) → Follows x

/-- P21, generalised: infinite causes only have infinite effects. -/
def InfiniteFromInfinite : Prop :=
  ∀ C x, P.produces C x → (∀ c, C c → P.infinite c) → P.infinite x

variable {P : Production}

theorem follows_infinite (hg : P.infinite P.god) (p21 : InfiniteFromInfinite P)
    {x : P.Thing} (h : Follows P x) : P.infinite x := by
  induction h with
  | god => exact hg
  | step C x hp _ ih => exact p21 C x hp ih

/-- P16, read as "everything follows in this sense", leaves nothing finite. -/
theorem no_finite_things (hg : P.infinite P.god) (p21 : InfiniteFromInfinite P)
    (p16 : ∀ x, Follows P x) : ∀ x, P.infinite x :=
  fun x => follows_infinite hg p21 (p16 x)

/-! P28's regress: finite thing `n` is produced by God and finite thing `n+1`. -/

def regress : Production where
  Thing := Option Nat
  god := none
  infinite := fun x => x = none
  produces := fun C x => ∃ n, x = some n ∧ C none ∧ C (some (n + 1))

theorem regress_p21 : InfiniteFromInfinite regress := by
  intro C x ⟨n, _, _, hc⟩ h
  exact absurd (h _ hc) (Option.some_ne_none (n + 1))

/-- Every finite thing has sufficient causes, including a finite one. -/
theorem regress_p28 (n : Nat) :
    regress.produces (fun c => c = none ∨ c = some (n + 1)) (some n) :=
  ⟨n, rfl, Or.inl rfl, Or.inr rfl⟩

/-- Yet no finite thing follows from God. -/
theorem regress_not_follows (n : Nat) : ¬ Follows regress (some n) :=
  fun h => Option.some_ne_none n (follows_infinite (P := regress) rfl regress_p21 h)

/-! The other reading: the chain of causes may go back for ever. -/

/-- x belongs to a collection in which everything is God or is produced by
causes that are also in the collection. -/
def FollowsUnending (P : Production) (x : P.Thing) : Prop :=
  ∃ S : P.Thing → Prop, S x ∧
    ∀ y, S y → y = P.god ∨ ∃ C, P.produces C y ∧ ∀ c, C c → S c

/-- On this reading every finite thing in the regress does follow. -/
theorem regress_follows_unending (x : regress.Thing) : FollowsUnending regress x := by
  refine ⟨fun _ => True, trivial, fun y _ => ?_⟩
  cases y with
  | none => exact Or.inl rfl
  | some n => exact Or.inr ⟨_, regress_p28 n, fun _ _ => trivial⟩

end Spinoza
