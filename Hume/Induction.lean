import Hume.Basic

/-! Section IV: the sceptical doubts. -/

namespace Hume.H4

/-- §4 ¶20-21. Every proposition is true however things are, false however they
are, or could go either way. -/
theorem a1 {World : Type} (p : World → Prop) :
    (∀ w, p w) ∨ (∀ w, ¬ p w) ∨ ((∃ w, p w) ∧ ∃ w, ¬ p w) := by
  by_cases h : ∀ w, p w
  · exact Or.inl h
  by_cases h' : ∀ w, ¬ p w
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨by simpa [Classical.not_forall, Classical.not_not] using h',
    Classical.not_forall.1 h⟩)

/-- Hume sorts by what can be conceived. If more can be conceived than could be,
a conceivable contrary does not show that a truth could have been otherwise. -/
theorem a1_needs_conceivability :
    ∃ (possible conceivable : Bool → Prop) (p : Bool → Prop),
      (∀ w, possible w → p w) ∧ ∃ w, conceivable w ∧ ¬ p w :=
  ⟨fun w => w = true, fun _ => True, fun w => w = true, fun _ h => h,
    false, trivial, Bool.false_ne_true⟩

/-- §4 ¶22. If every step from one fact to an unobserved one is causal, an
inference to the absent runs through a cause. -/
theorem a2 {F : Type} (indicates causal : F → F → Prop)
    (onlyCausal : ∀ x y, indicates x y → causal x y) (x y z : F)
    (h₁ : indicates x y) (h₂ : indicates y z) : causal x y ∧ causal y z :=
  ⟨onlyCausal x y h₁, onlyCausal y z h₂⟩

/-- Something must rule out other links: here one fact always accompanies another
though neither causes it and nothing causes both. -/
theorem a2_needs_only_causal :
    ∃ (causes : Bool → Bool → Prop) (holds : Bool → Bool → Prop),
      (∀ w, holds w false ↔ holds w true) ∧ (∀ x y, ¬ causes x y) :=
  ⟨fun _ _ => False, fun _ _ => True, fun _ => Iff.rfl, fun _ _ h => h⟩

/-- §4 ¶23-25. If any effect can be joined to any appearance, no rule that looks
only at the appearance is right in every world. -/
theorem a3 {A E : Type} (e₁ e₂ : E) (distinct : e₁ ≠ e₂) (rule : A → E) (a : A) :
    ∃ world : A → E, world a ≠ rule a := by
  by_cases h : rule a = e₁
  · exact ⟨fun _ => e₂, fun h' => distinct (h ▸ h'.symm)⟩
  · exact ⟨fun _ => e₁, fun h' => h h'.symm⟩

/-- §4 ¶26-27. Any finite record of a law fits another law that parts from it. -/
theorem a4 (law : Nat → Nat) (n : Nat) :
    ∃ other : Nat → Nat, (∀ i, i < n → other i = law i) ∧ other n ≠ law n := by
  refine ⟨fun i => if i < n then law i else law i + 1, fun i hi => ?_, ?_⟩
  · simp [hi]
  · simp

/-- §4 ¶28. Facts rest on causes, causes on experience, experience on the
uniformity principle. "Rests on" passes along the chain. -/
theorem a5 {T : Type} (on : T → T → Prop) (trans : ∀ x y z, on x y → on y z → on x z)
    (facts causes experience uniformity : T) (h₁ : on facts causes)
    (h₂ : on causes experience) (h₃ : on experience uniformity) : on facts uniformity :=
  trans _ _ _ h₁ (trans _ _ _ h₂ h₃)

/-- A thing: how it looks, and what it can do. -/
structure Body where
  looks : Bool
  nourishes : Bool

/-- §4 ¶29. All the bread so far looked like bread and nourished. The next thing
that looks like it need not. -/
theorem a6 (n : Nat) :
    ∃ bread : Nat → Body, (∀ i, i < n → bread i = ⟨true, true⟩) ∧ bread n = ⟨true, false⟩ := by
  refine ⟨fun i => ⟨true, decide (i < n)⟩, fun i hi => ?_, ?_⟩
  · simp [hi]
  · simp

/-- §4 ¶30. No demonstration from the past: whatever was seen, both
continuations are consistent with it. -/
theorem a7 (n : Nat) (obs : History) :
    ¬ ∃ b, ∀ h : History, Agrees n obs h → h n = b := by
  intro ⟨b, hb⟩
  obtain ⟨h, ha, hn⟩ := extend n obs (!b)
  have := hb h ha
  rw [hn] at this
  cases b <;> simp at this

/-- §4 ¶30. No argument from experience either, if every such argument rests on
the principle it would prove: then the principle would rest on itself. -/
theorem a8 {T : Type} (on : T → T → Prop) (trans : ∀ x y z, on x y → on y z → on x z)
    (irrefl : ∀ x, ¬ on x x) (probable uniformity : T)
    (allProbable : on probable uniformity) : ¬ on uniformity probable :=
  fun h => irrefl uniformity (trans _ _ _ h allProbable)

/-! #### What the second horn leaves out

Millican's gap: probability reckoned before any experience. Two ways of being
indifferent give opposite answers. -/

/-- All runs of `n` outcomes. -/
def runs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (runs n).map (true :: ·) ++ (runs n).map (false :: ·)

/-- Every run equally likely: among the runs that share a past, as many go on one
way as the other. The past teaches nothing, and Hume's conclusion holds. -/
theorem a8_sequences (past : List Bool) :
    ((runs (past.length + 1)).count (past ++ [true])) =
      (runs (past.length + 1)).count (past ++ [false]) := by
  have key : ∀ (p : List Bool) (b : Bool), (runs (p.length + 1)).count (p ++ [b]) = 1 := by
    intro p
    have inj : ∀ (x : Bool) (l : List (List Bool)) (r : List Bool),
        (l.map (x :: ·)).count (x :: r) = l.count r := by
      intro x l r
      induction l with
      | nil => rfl
      | cons a l ih => simp [List.count_cons, ih]
    have miss : ∀ (x y : Bool) (l : List (List Bool)) (r : List Bool), x ≠ y →
        (l.map (x :: ·)).count (y :: r) = 0 := by
      intro x y l r hxy
      exact List.count_eq_zero.2 (by simp [hxy])
    induction p with
    | nil => intro b; cases b <;> decide
    | cons a p ih =>
      intro b
      show (runs (p.length + 1 + 1)).count (a :: (p ++ [b])) = 1
      rw [runs, List.count_append]
      cases a
      · rw [miss true false _ _ (by decide), inj, ih]
      · rw [inj, miss false true _ _ (by decide), ih]
  rw [key, key]

/-- Every *proportion* of successes equally likely: the weight of one run of `n`
trials with `k` successes, times `(n+1)!`. -/
def weight (n k : Nat) : Nat := fact k * fact (n - k)

/-- These weights agree with themselves: a run splits into its two
continuations. -/
theorem weight_splits (n k : Nat) (h : k ≤ n) :
    weight n k * (n + 2) = weight (n + 1) (k + 1) + weight (n + 1) k := by
  have e₁ : n + 1 - (k + 1) = n - k := by omega
  have e₂ : n + 1 - k = n - k + 1 := by omega
  have e₃ : n + 2 = (k + 1) + (n - k + 1) := by omega
  simp only [weight, e₁, e₂, fact]
  rw [e₃, Nat.mul_add, Nat.mul_comm (fact k * fact (n - k)) (k + 1),
    Nat.mul_comm (fact k * fact (n - k)) (n - k + 1)]
  simp only [Nat.mul_assoc, Nat.mul_left_comm]

/-- Laplace's rule: after `n` successes and no failure, success is to failure as
`n+1` to `1`. The past now counts, with no principle learned from experience. -/
theorem a8_needs_no_apriori (n : Nat) :
    weight (n + 1) (n + 1) = (n + 1) * weight (n + 1) n := by
  have e : n + 1 - n = 1 := by omega
  simp [weight, e, fact]

/-- §4 ¶31. "If this conclusion were formed by reason, it would be as perfect
upon one instance." Reason of Laplace's kind gives 2/3 after one instance and
101/102 after a hundred. -/
theorem a9_refutes_invariance : (1 + 1) * (100 + 2) ≠ (100 + 1) * (1 + 2) := by decide

/-- Read of demonstration, ¶31 holds: a hundred instances entail no more about
the next than one does. -/
theorem a9_demonstrative (n : Nat) : ∀ b, ∃ h : History,
    (∀ i, i < n → h i = true) ∧ h n = b :=
  fun b => extend n (fun _ => true) b

/-- §4 ¶32. Grant that past bodies had the hidden power as well as the look. The
look can go on without the power, from any moment. -/
theorem a10 (now : Nat) : ∃ body : Nat → Body,
    (∀ t, t < now → body t = ⟨true, true⟩) ∧ ∀ t, now ≤ t → (body t).looks = true ∧
      (body t).nourishes = false := by
  refine ⟨fun t => ⟨true, decide (t < now)⟩, fun t ht => by simp [ht], fun t ht => ?_⟩
  exact ⟨rfl, by simp; omega⟩

/-- §4 ¶33. Children infer, and not by argument. If whatever children do without
argument adults do without it too, then adults do. -/
theorem a11 {Agent : Type} (infers argues : Agent → Prop) (child adult : Agent)
    (sameWay : (infers child ∧ ¬ argues child) → infers adult → ¬ argues adult)
    (h : infers child) (simple : ¬ argues child) (h' : infers adult) : ¬ argues adult :=
  sameWay ⟨h, simple⟩ h'

/-- Without that premise, the same inference is drawn with argument and without. -/
theorem a11_needs_same_way :
    ∃ infers argues : Bool → Prop,
      infers false ∧ ¬ argues false ∧ infers true ∧ argues true :=
  ⟨fun _ => True, fun a => a = true, trivial, Bool.false_ne_true, trivial, rfl⟩

end Hume.H4
