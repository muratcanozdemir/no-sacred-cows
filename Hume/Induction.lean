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

/-- With only one way the world can go, a rule fixed beforehand is right. -/
theorem a3_needs_free_combination {A E : Type} (law : A → E) (a : A) :
    ∃ (possible : (A → E) → Prop) (rule : A → E), possible law ∧
      ∀ world, possible world → world a = rule a :=
  ⟨fun w => w = law, law, rfl, fun _ h => h ▸ rfl⟩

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

/-! #### Replies to the second horn

The Uniformity Principle cannot say that *whatever* has held will go on holding.
Goodman's point: "seen before time `n`" has held of everything seen. -/
theorem a8_needs_restriction (n : Nat) :
    ¬ ∀ quality : Nat → Prop, (∀ i, i < n → quality i) → quality n :=
  fun h => Nat.lt_irrefl n (h (fun i => i < n) (fun _ hi => hi))

/-- Sober and Okasha: each inference may rest on its own presupposition, without
any one principle behind them all. That each has one does not give one for all. -/
theorem a8_needs_one_principle :
    ∃ rests : Bool → Bool → Prop, (∀ i, ∃ p, rests i p) ∧ ¬ ∃ p, ∀ i, rests i p :=
  ⟨Eq, fun i => ⟨i, rfl⟩, fun ⟨_, h⟩ => Bool.false_ne_true ((h false).trans (h true).symm)⟩

/-- Then there is no circle but a regress. It helps only if the regress may run
for ever: where every warrant is borrowed from an earlier one and no chain of
borrowing is endless, nothing is warranted. -/
theorem a8_regress {C : Type} (from_ : C → C → Prop) (warranted : C → Prop)
    (borrowed : ∀ c, warranted c → ∃ p, from_ p c ∧ warranted p)
    (ends : WellFounded from_) (c : C) : ¬ warranted c := by
  induction ends.apply c with
  | intro x _ ih =>
    intro h
    obtain ⟨p, hp, hw⟩ := borrowed x h
    exact ih p hp hw

/-- Millican's step from "facts rest on uniformity" and "uniformity does not rest
on reason" to "facts do not rest on reason" is not given by "rests on" being
transitive and never circular. Facts might rest on reason by another road. It
needs that they have no authority but what comes through the principle. -/
theorem a8_needs_all_authority :
    ∃ on : Fin 3 → Fin 3 → Prop, (∀ x y z, on x y → on y z → on x z) ∧ (∀ x, ¬ on x x) ∧
      on 0 1 ∧ ¬ on 1 2 ∧ on 0 2 :=
  ⟨fun x y => x = 0 ∧ y ≠ 0, fun _ _ _ h h' => ⟨h.1, h'.2⟩, fun x h => h.2 h.1,
    ⟨rfl, by decide⟩, fun h => absurd h.1 (by decide), ⟨rfl, by decide⟩⟩

/-- Both priors of this section ignore the order of the outcomes. So ignoring
order ("exchangeability") is not enough to make the past count. -/
theorem a8_exchange_needs_more (r s : List Bool) (h : r.Perm s) :
    weight r.length (r.count true) = weight s.length (s.count true) := by
  rw [h.length_eq, h.count_eq]

/-! #### Williams and Stove: samples match their populations

A population of twenty, `k` of them nourishing, and samples of ten. -/

def choose (n k : Nat) : Nat := if k ≤ n then fact n / (fact k * fact (n - k)) else 0

/-- The number of samples of ten that contain `j` nourishing ones. -/
def samples (k j : Nat) : Nat := choose k j * choose (20 - k) (10 - j)

/-- Those whose share is within a fifth of the population's. -/
def matching (k : Nat) : Nat :=
  ((List.range 11).filter fun j => decide (k ≤ 2 * j + 4 ∧ 2 * j ≤ k + 4)).map (samples k)
    |>.sum

/-- Whatever the population is like, most samples match it. -/
theorem a8_most_samples_match : ∀ k, k < 21 → 2 * matching k > choose 20 10 := by decide

/-- That does not make it probable, of a sample in hand, that *it* matches. Let
populations half nourishing be a million times as common as wholly nourishing
ones, and draw ten that all nourish: most likely the population is half. Hacking
and Maher's objection. -/
theorem a8_needs_prior :
    1000000 * samples 10 10 > 1 * samples 20 10 ∧ 0 < samples 20 10 := by decide

/-- Laplace's rule: after `n` instances, all one way, the probability that the next goes the
same way, as numerator and denominator. -/
def succession (n : Nat) : Nat × Nat := (n + 1, n + 2)

/-- §4 ¶31. "If this conclusion were formed by reason, it would be as perfect
upon one instance." Reason of Laplace's kind gives 2/3 after one instance and
101/102 after a hundred. -/
theorem a9_refutes_invariance :
    (succession 1).1 * (succession 100).2 ≠ (succession 100).1 * (succession 1).2 := by decide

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

/-- ¶33's own step. What a child argues must be simple enough for us to produce;
we can produce no such argument; so the child does not argue. -/
theorem a11_child {Argument : Type} (childUses weCanGive : Argument → Prop)
    (simple : ∀ a, childUses a → weCanGive a) (none : ∀ a, ¬ weCanGive a) :
    ∀ a, ¬ childUses a :=
  fun a h => none a (simple a h)

/-- A child might follow a reason that no one can state. -/
theorem a11_needs_simplicity :
    ∃ childUses weCanGive : Unit → Prop, childUses () ∧ ∀ a, ¬ weCanGive a :=
  ⟨fun _ => True, fun _ => False, trivial, fun _ h => h⟩

end Hume.H4
