import Responsibility.Hands

/-! Regularity cannot be left out on the strength of the other properties the
theorem uses. Here is a game with three outcomes, and a choice of best and worst
strategies meeting every condition in `Ranking`, with no voids, no fragmentation
and no dictator.

It does **not** show that probabilities can produce these best and worst
strategies, so it is not a counterexample to the theorem without regularity.
That question is open here.

The game: `d` picks an outcome. `j` and `k` each pick a number from 0 to 2, and
`k` may also abstain. If `k` abstains the outcome is `d`'s, and otherwise it is
the sum of the other two numbers modulo 3. -/

namespace Responsibility.Hands.Sharpness

open Classical

def width : Fin 3 → Nat
  | 0 => 3
  | 1 => 3
  | 2 => 4

abbrev S (i : Fin 3) : Type := Fin (width i)

def game (p : Play S) : Fin 3 :=
  let a : Fin 3 := p 1
  let b : Fin 4 := p 2
  if b.val = 3 then p 0 else ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩

/-! Plays numbered 0 to 35, sets of outcomes and of players as bit masks, so
that the kernel can check the conditions case by case. -/

def dig (i p : Nat) : Nat := match i with
  | 0 => p / 12
  | 1 => p / 4 % 3
  | _ => p % 4

def out (p : Nat) : Nat := if p % 4 = 3 then p / 12 else (p / 4 % 3 + p % 4) % 3

def agree (T p q : Nat) : Bool := (List.range 3).all fun j => !T.testBit j || dig j q == dig j p

def forces (p T A : Nat) : Bool := (List.range 36).all fun q => !agree T p q || A.testBit (out q)

def eff (i A p : Nat) : Bool :=
  (List.range 8).any fun T => T.testBit i && forces p T A && !forces p (T - 2 ^ i) A

/-- `d` avoids a set best by voting outside it, `j` by not saying 0, `k` by
abstaining. A set that is empty or everything is avoided equally well by all. -/
def best (i A s : Nat) : Bool :=
  A == 0 || A == 7 || (match i with | 0 => !A.testBit s | 1 => s != 0 | _ => s == 3)

def resp (i A p : Nat) : Bool := eff i A p && !best i A (dig i p)

theorem completeB : ((List.range 36).all fun p => (List.range 8).all fun A =>
    A == 0 || A == 7 || !A.testBit (out p) || (List.range 3).any fun i => resp i A p) = true := by
  decide +kernel

theorem uniformB : ((List.range 36).all fun p => (List.range 3).all fun i =>
    (List.range 8).all fun A => !resp i A p ||
      (List.range 3).all fun j => (List.range 8).all fun B => !resp j B p || resp j A p) = true := by
  decide +kernel

theorem idleB : ((List.range 3).all fun i => (List.range 8).all fun A => (List.range 4).all fun s =>
    (i != 2 && s == 3) || best i A s ||
      (List.range 36).any fun p => dig i p == s && eff i A p) = true := by
  decide +kernel

theorem bitsB : ∀ t : Fin 8, ∀ i j : Fin 3, t.val.testBit i.val = true →
    (t.val - 2 ^ i.val).testBit j.val = (t.val.testBit j.val && decide (j ≠ i)) := by
  decide +kernel

/-! The numbering matches the game. -/

def idx (p : Play S) : Nat :=
  let d : Fin 3 := p 0
  let a : Fin 3 := p 1
  let b : Fin 4 := p 2
  12 * d.val + 4 * a.val + b.val

theorem idx_lt (p : Play S) : idx p < 36 := by
  have h0 : (p 0).val < 3 := (p 0).isLt
  have h1 : (p 1).val < 3 := (p 1).isLt
  have h2 : (p 2).val < 4 := (p 2).isLt
  simp only [idx]; omega

theorem cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem dig_idx (p : Play S) (i : Fin 3) : dig i.val (idx p) = (p i).val := by
  have h0 : (p 0).val < 3 := (p 0).isLt
  have h1 : (p 1).val < 3 := (p 1).isLt
  have h2 : (p 2).val < 4 := (p 2).isLt
  rcases cases3 i with rfl | rfl | rfl <;> simp [dig, idx] <;> omega

def play (n : Nat) : Play S
  | 0 => (⟨n / 12 % 3, by omega⟩ : Fin 3)
  | 1 => (⟨n / 4 % 3, by omega⟩ : Fin 3)
  | 2 => (⟨n % 4, by omega⟩ : Fin 4)

theorem idx_play {n : Nat} (h : n < 36) : idx (play n) = n := by
  simp only [idx, play]; omega

theorem out_table : ∀ (d a : Fin 3) (b : Fin 4), out (12 * d.val + 4 * a.val + b.val) =
    (if b.val = 3 then d else ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3).val := by
  decide +kernel

theorem out_idx (p : Play S) : out (idx p) = (game p).val := out_table (p 0) (p 1) (p 2)

noncomputable def mask (A : Fin 3 → Prop) : Nat :=
  (if A 0 then 1 else 0) + (if A 1 then 2 else 0) + (if A 2 then 4 else 0)

theorem mask_lt (A : Fin 3 → Prop) : mask A < 8 := by
  unfold mask; split <;> split <;> split <;> omega

theorem mask_bit (A : Fin 3 → Prop) (x : Fin 3) : (mask A).testBit x.val = true ↔ A x := by
  rcases cases3 x with rfl | rfl | rfl <;> unfold mask <;>
    by_cases h0 : A 0 <;> by_cases h1 : A 1 <;> by_cases h2 : A 2 <;>
    simp [h0, h1, h2, Nat.testBit_succ]

theorem mask_proper {A : Fin 3 → Prop} (h : Proper A) : mask A ≠ 0 ∧ mask A ≠ 7 := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  constructor
  · intro e
    have := (mask_bit A x).2 hx
    rw [e, Nat.zero_testBit] at this
    exact Bool.noConfusion this
  · intro e
    apply hy
    apply (mask_bit A y).1
    rw [e]
    rcases cases3 y with rfl | rfl | rfl <;> decide

theorem forces_iff (p : Play S) (T : Fin 3 → Prop) (t : Nat)
    (ht : ∀ j : Fin 3, t.testBit j.val = true ↔ T j) (A : Fin 3 → Prop) :
    Forces game p T A ↔ forces (idx p) t (mask A) = true := by
  have hag : ∀ q : Play S, agree t (idx p) (idx q) = true ↔ ∀ j, T j → q j = p j := by
    intro q
    simp only [agree, List.all_eq_true, List.mem_range]
    constructor
    · intro h j hj
      have := h j.val j.isLt
      rw [dig_idx, dig_idx, (ht j).2 hj] at this
      exact Fin.ext (by simpa using this)
    · intro h j hj
      by_cases hb : t.testBit j = true
      · have e := h ⟨j, hj⟩ ((ht ⟨j, hj⟩).1 hb)
        rw [dig_idx q ⟨j, hj⟩, dig_idx p ⟨j, hj⟩, e]
        simp
      · simp [hb]
  simp only [forces, List.all_eq_true, List.mem_range]
  constructor
  · intro h n hn
    have hq := h (play n)
    rw [← idx_play hn]
    by_cases ha : agree t (idx p) (idx (play n)) = true
    · rw [out_idx, (mask_bit _ _).2 (hq ((hag _).1 ha))]
      simp
    · simp [ha]
  · intro h q hq
    have := h (idx q) (idx_lt q)
    rw [(hag q).2 hq, out_idx] at this
    exact (mask_bit _ _).1 (by simpa using this)

theorem effective_iff (i : Fin 3) (A : Fin 3 → Prop) (p : Play S) :
    Effective game i A p ↔ eff i.val (mask A) (idx p) = true := by
  have minus : ∀ (t : Nat) (_ : t < 8) (T : Fin 3 → Prop),
      (∀ j : Fin 3, t.testBit j.val = true ↔ T j) → T i →
      ∀ j : Fin 3, (t - 2 ^ i.val).testBit j.val = true ↔ (T j ∧ j ≠ i) := by
    intro t ht T h hi j
    rw [bitsB ⟨t, ht⟩ i j ((h i).2 hi)]
    simp [h j]
  simp only [eff, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨T, hi, hf, hn⟩
    have h : ∀ j : Fin 3, (mask T).testBit j.val = true ↔ T j := mask_bit T
    refine ⟨mask T, mask_lt T, ?_⟩
    rw [(h i).2 hi, (forces_iff p T _ h A).1 hf]
    have : forces (idx p) (mask T - 2 ^ i.val) (mask A) = false := by
      apply Bool.eq_false_iff.2
      intro hc
      exact hn ((forces_iff p _ _ (minus _ (mask_lt T) T h hi) A).2 hc)
    simp [this]
  · rintro ⟨t, ht, h⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hi, hf⟩, hn⟩ := h
    let T : Fin 3 → Prop := fun j => t.testBit j.val = true
    have hT : ∀ j : Fin 3, t.testBit j.val = true ↔ T j := fun _ => Iff.rfl
    refine ⟨T, hi, (forces_iff p T t hT A).2 hf, fun hc => ?_⟩
    have := (forces_iff p _ _ (minus t ht T hT hi) A).1 hc
    rw [hn] at this
    exact Bool.noConfusion this

noncomputable def ranking : Ranking game where
  best i A s := Sharpness.best i.val (mask A) s.val = true
  worst i A s := mask A = 0 ∨ mask A = 7 ∨ Sharpness.best i.val (mask A) s.val = false
  worst_exists i x := by
    rcases cases3 i with rfl | rfl | rfl
    · refine ⟨x, .inr (.inr ?_)⟩
      have h := (mask_bit (· = x) x).2 rfl
      have hp : Proper (fun o : Fin 3 => o = x) := by
        refine ⟨⟨x, rfl⟩, ?_⟩
        by_cases h : x = 0
        · exact ⟨1, by subst h; decide⟩
        · exact ⟨0, fun e => h e.symm⟩
      have := mask_proper hp
      simp [Sharpness.best, this, h]
    all_goals
      refine ⟨(⟨0, by decide⟩ : S _), ?_⟩
      by_cases h0 : mask (· = x) = 0
      · exact .inl h0
      by_cases h7 : mask (· = x) = 7
      · exact .inr (.inl h7)
      exact .inr (.inr (by simp [Sharpness.best, h0, h7]))
  flat i A s hb hw t := by
    have : mask A = 0 ∨ mask A = 7 := by
      rcases hw with h | h | h
      · exact .inl h
      · exact .inr h
      · rw [hb] at h; exact Bool.noConfusion h
    refine ⟨?_, ?_⟩
    · rcases this with h | h <;> simp [Sharpness.best, h]
    · rcases this with h | h
      · exact .inl h
      · exact .inr (.inl h)
  idle i A s h := by
    have hb := idleB
    simp only [List.all_eq_true, List.mem_range] at hb
    have hs : s.val < width i := s.isLt
    have hs4 : s.val < 4 := by
      rcases cases3 i with rfl | rfl | rfl <;> simp [width] at hs <;> omega
    have := hb i.val i.isLt (mask A) (mask_lt A) s.val hs4
    have h3 : (i.val != 2 && s.val == 3) = false := by
      rcases cases3 i with rfl | rfl | rfl <;> simp [width] at hs ⊢ <;> omega
    rw [h3, Bool.false_or, Bool.or_eq_true] at this
    rcases this with this | this
    · exact this
    · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨n, hn, hd, he⟩ := this
      refine absurd ?_ (h (play n) (Fin.ext ?_))
      · rw [effective_iff, idx_play hn]; exact he
      · rw [← dig_idx, idx_play hn, hd]

theorem responsible_iff (i : Fin 3) (A : Fin 3 → Prop) (p : Play S) :
    Responsible ranking i A p ↔ resp i.val (mask A) (idx p) = true := by
  simp [Responsible, resp, ranking, effective_iff, dig_idx]

theorem complete : Complete ranking := by
  intro p A hA hm
  have h := completeB
  simp only [List.all_eq_true, List.mem_range] at h
  have := h (idx p) (idx_lt p) (mask A) (mask_lt A)
  have hp := mask_proper hA
  rw [out_idx, (mask_bit _ _).2 hm] at this
  simp [hp] at this
  obtain ⟨i, hi, hr⟩ := this
  exact ⟨⟨i, hi⟩, (responsible_iff _ _ _).2 hr⟩

theorem uniform : Uniform ranking := by
  intro p i j A B _ _ hi hj
  have h := uniformB
  simp only [List.all_eq_true, List.mem_range] at h
  have h1 := h (idx p) (idx_lt p) i.val i.isLt (mask A) (mask_lt A)
  rw [(responsible_iff _ _ _).1 hi, Bool.not_true, Bool.false_or] at h1
  simp only [List.all_eq_true, List.mem_range] at h1
  have h2 := h1 j.val j.isLt (mask B) (mask_lt B)
  rw [(responsible_iff _ _ _).1 hj, Bool.not_true, Bool.false_or] at h2
  exact (responsible_iff _ _ _).2 h2

theorem not_dictatorial : ¬ Dictatorial game := by
  rintro ⟨i, h⟩
  have key : ∀ i : Fin 3, ∀ s : Fin 4, s.val < width i →
      ∃ n : Fin 36, dig i.val n.val = s.val ∧ out n.val ≠ 0 := by
    unfold width; decide +kernel
  obtain ⟨s, hs⟩ := h 0
  have hw : width i ≤ 4 := by rcases cases3 i with rfl | rfl | rfl <;> decide
  obtain ⟨n, hd, ho⟩ := key i ⟨s.val, Nat.lt_of_lt_of_le s.isLt hw⟩ s.isLt
  have := hs (play n.val) (Fin.ext (by rw [← dig_idx, idx_play n.isLt]; exact hd))
  apply ho
  rw [← idx_play n.isLt, out_idx, this]
  rfl

theorem not_regular : ¬ Regular ranking := by
  intro h
  have hp : Proper (fun o : Fin 3 => o = 0) := proper_eq (a := (0 : Fin 3)) (b := 1) (by decide)
  have hp' : Proper (fun o : Fin 3 => ¬ o = 0) := proper_ne (a := (1 : Fin 3)) (by decide)
  have h1 := mask_proper hp
  have h2 := mask_proper hp'
  have := h 1 (· = 0) (⟨0, by decide⟩ : Fin 3) (.inr (.inr (by simp [Sharpness.best, h1])))
  simp [ranking, Sharpness.best, h2] at this

/-- **Without regularity the other conditions do not give a dictator.** -/
theorem needs_regularity : ∃ R : Ranking game,
    Complete R ∧ Uniform R ∧ ¬ Regular R ∧ ¬ Dictatorial game :=
  ⟨ranking, complete, uniform, not_regular, not_dictatorial⟩

end Responsibility.Hands.Sharpness
