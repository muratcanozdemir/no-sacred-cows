import Locke.Person

/-! §15, §18, §20, §24, §28: desert. `A x y` says that `x` may justly be
punished or rewarded for what `y` did. -/

namespace Locke

/-- The brave officer: stage 2 (general) is conscious of stage 1 (officer), who
is conscious of stage 0 (boy). -/
def officer (x y : Fin 3) : Prop := (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

/-- Consciousness cannot be both sufficient and necessary here (Berkeley, Reid). -/
theorem officer_refutes_criterion :
    ¬ ∃ P, Equivalence P ∧ Sufficient officer P ∧ Necessary officer P := by
  intro h
  have t := (criterion_iff_transitive officer).1 h 2 1 0
    (.inr (.inl (.inl ⟨rfl, rfl⟩))) (.inr (.inl (.inr ⟨rfl, rfl⟩)))
  simp [Direct, officer] at t

/-- By chains the general is the boy. -/
theorem officer_chain : Chain officer 2 0 :=
  Chain.trans officer (chain_sufficient officer 2 1 (.inl ⟨rfl, rfl⟩))
    (chain_sufficient officer 1 0 (.inr ⟨rfl, rfl⟩))

/-- **The chain repair against §28.** Let a person be accountable for all and
only what that person did (§18), persons be chains, and no one be accountable
for what they cannot reach by consciousness (§28). The general refutes this. -/
theorem chain_repair_refutes_desert :
    ¬ ∃ A : Fin 3 → Fin 3 → Prop,
      (∀ x y, A x y ↔ Chain officer x y) ∧ (∀ x y, A x y → x = y ∨ officer x y) := by
  intro ⟨A, same, reach⟩
  have h := reach 2 0 ((same 2 0).2 officer_chain)
  simp [officer] at h

/-- Drop "all that person did" and the other two hold together: desert follows
consciousness, inside a person who is wider than it. -/
theorem desert_needs_narrowing :
    ∃ A : Fin 3 → Fin 3 → Prop,
      (∀ x y, A x y → Chain officer x y) ∧ (∀ x y, A x y → x = y ∨ officer x y) ∧
      Chain officer 2 0 ∧ ¬ A 2 0 := by
  refine ⟨fun x y => x = y ∨ officer x y, ?_, fun _ _ a => a, officer_chain,
    by simp [officer]⟩
  intro x y a
  rcases a with e | c
  · exact e ▸ .refl x
  · exact chain_sufficient officer x y c

/-- §24: the sober man, conscious of nothing the drunk man did, and not
conversely, is on the necessity reading another person, though Locke says he is
"just as much the same person" as the sleepwalker. -/
theorem drunk_sober_not_one {α : Type} {C P : α → α → Prop} (n : Necessary C P)
    {sober drunk : α} (ne : sober ≠ drunk) (a : ¬ C sober drunk)
    (b : ¬ C drunk sober) : ¬ P sober drunk := by
  intro p
  rcases n _ _ p with h | h | h
  · exact ne h
  · exact a h
  · exact b h

/-- §15: if seeming to recall a deed that *was* done suffices to be its doer's
person, punishing the recaller is never punishing for another person's deed.
What §15 leaves to God's goodness is then only the deed never done, and the
substance that gets hurt (Alston and Bennett). -/
theorem recalled_deeds_are_ones_own {α Deed : Type} {P : α → α → Prop}
    (seems : α → Deed → Prop) (agent : Deed → α)
    (s : ∀ x d, seems x d → P x (agent d)) :
    ¬ ∃ x d, seems x d ∧ ¬ P x (agent d) :=
  fun ⟨x, d, h, n⟩ => n (s x d h)

/-- §22 and §26: "whatsoever any substance has thought or done, which I cannot
recollect ... will no more belong to me". The chain repair gives the general the
boy's deed, which the general cannot recollect. So the text rejects the repair:
this is necessity pair by pair. -/
theorem chain_repair_not_pairwise :
    ¬ Necessary officer (Chain officer) := by
  intro n
  have h := n 2 0 officer_chain
  simp [officer] at h

end Locke
