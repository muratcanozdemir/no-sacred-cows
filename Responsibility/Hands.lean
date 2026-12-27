/-! Braham and van Hees, “Voids or Fragmentation”: in a game with three or more
outcomes, if no feature of an outcome is ever without someone responsible for it
(completeness) and all who bear responsibility bear it for the same features
(uniformity), then some player can force any outcome.

Only the direction of the regularity assumption that the paper states is used.
Probabilities enter through which strategies are best and worst at avoiding a
set of outcomes. Definitions follow appendix A of the preprint. -/

namespace Responsibility.Hands

open Classical

variable {n : Nat} {S : Fin n → Type} {X : Type}

abbrev Play (S : Fin n → Type) := ∀ i, S i

/-- Everyone in `T` playing as in `p` settles that the outcome is in `A`. -/
def Forces (π : Play S → X) (p : Play S) (T : Fin n → Prop) (A : X → Prop) : Prop :=
  ∀ q : Play S, (∀ j, T j → q j = p j) → A (π q)

/-- `i`'s strategy is a needed part of something that settles `A` (Def. 2). -/
def Effective (π : Play S → X) (i : Fin n) (A : X → Prop) (p : Play S) : Prop :=
  ∃ T : Fin n → Prop, T i ∧ Forces π p T A ∧ ¬ Forces π p (fun j => T j ∧ j ≠ i) A

/-- A set of outcomes that is neither empty nor everything. -/
def Proper (A : X → Prop) : Prop := (∃ x, A x) ∧ ∃ x, ¬ A x

/-- Which strategies have the most and the least avoidance potential for a set.
The last three fields hold for any probabilities, the potential being the
probability of not being effective. -/
structure Ranking (π : Play S → X) where
  best : ∀ i, (X → Prop) → S i → Prop
  worst : ∀ i, (X → Prop) → S i → Prop
  worst_exists : ∀ i x, ∃ s, worst i (· = x) s
  flat : ∀ i A s, best i A s → worst i A s → ∀ t, best i A t ∧ worst i A t
  idle : ∀ i A s, (∀ p : Play S, p i = s → ¬ Effective π i A p) → best i A s

variable {π : Play S → X} (R : Ranking π)

/-- The regularity assumption, in the direction the paper states it. -/
def Regular : Prop := ∀ i A s, R.worst i A s → R.best i (fun o => ¬ A o) s

/-- Def. 4: effective, and some other strategy would have avoided better. -/
def Responsible (i : Fin n) (A : X → Prop) (p : Play S) : Prop :=
  Effective π i A p ∧ ¬ R.best i A (p i)

/-- Def. 6: no voids. -/
def Complete : Prop := ∀ p A, Proper A → A (π p) → ∃ i, Responsible R i A p

/-- Def. 5: no fragmentation. -/
def Uniform : Prop := ∀ p i j A B, Proper A → Proper B →
  Responsible R i A p → Responsible R j B p → Responsible R j A p

/-- Def. 7. -/
def Dictatorial (π : Play S → X) : Prop := ∃ i, ∀ x, ∃ s : S i, ∀ p : Play S, p i = s → π p = x

def set (p : Play S) (i : Fin n) (s : S i) : Play S :=
  fun j => if h : j = i then h ▸ s else p j

@[simp] theorem set_self (p : Play S) (i : Fin n) (s : S i) : set p i s i = s := by
  simp [set]

theorem set_other (p : Play S) {i j : Fin n} (s : S i) (h : j ≠ i) : set p i s j = p j := by
  simp [set, h]

theorem effective_mem {i A p} (h : Effective π i A p) : A (π p) := by
  obtain ⟨_, _, hf, _⟩ := h
  exact hf p fun _ _ => rfl

theorem effective_proper {i A p} (h : Effective π i A p) : Proper A := by
  refine ⟨⟨_, effective_mem h⟩, ?_⟩
  obtain ⟨_, _, _, hn⟩ := h
  apply Classical.byContradiction
  intro hall
  exact hn fun q _ => Classical.byContradiction fun hq => hall ⟨_, hq⟩

theorem proper_ne {a b : X} (h : a ≠ b) : Proper (fun o => ¬ o = b) :=
  ⟨⟨a, h⟩, ⟨b, fun hb => hb rfl⟩⟩

theorem proper_eq {a b : X} (h : a ≠ b) : Proper (· = a) :=
  ⟨⟨a, rfl⟩, ⟨b, fun hb => h hb.symm⟩⟩

/-- Three different outcomes. -/
def Three (X : Type) : Prop := ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem third (h3 : Three X) (x y : X) : ∃ z, z ≠ x ∧ z ≠ y := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
  by_cases ha : a ≠ x ∧ a ≠ y
  · exact ⟨a, ha⟩
  by_cases hb : b ≠ x ∧ b ≠ y
  · exact ⟨b, hb⟩
  refine ⟨c, fun hcx => ?_, fun hcy => ?_⟩ <;> grind

/-- A responsible player is responsible for everything about the outcome. -/
theorem full (hc : Complete R) (hu : Uniform R) {i A p} (h : Responsible R i A p)
    {B : X → Prop} (hB : Proper B) (hm : B (π p)) : Responsible R i B p := by
  obtain ⟨j, hj⟩ := hc p B hB hm
  exact hu p j i B A hB (effective_proper h.1) hj h

/-- So a responsible player's strategy is not best at avoiding “not `w`”. -/
theorem not_best_ne (hc : Complete R) (hu : Uniform R) {i A p}
    (h : Responsible R i A p) {w : X} (hw : π p ≠ w) : ¬ R.best i (fun o => ¬ o = w) (p i) :=
  (full R hc hu h (proper_ne hw) hw).2

/-- Best at avoiding “not `y`” and “not `w`”, for two different outcomes. -/
def Universal (i : Fin n) (s : S i) : Prop :=
  ∃ y w : X, y ≠ w ∧ R.best i (fun o => ¬ o = y) s ∧ R.best i (fun o => ¬ o = w) s

theorem universal_best (hc : Complete R) (hu : Uniform R) {i s} (h : Universal R i s)
    (A : X → Prop) : R.best i A s := by
  by_cases he : ∃ p : Play S, p i = s ∧ Effective π i A p
  · obtain ⟨p, rfl, he⟩ := he
    apply Classical.byContradiction
    intro hb
    have hr : Responsible R i A p := ⟨he, hb⟩
    obtain ⟨y, w, hyw, hy, hw⟩ := h
    by_cases hp : π p = y
    · exact not_best_ne R hc hu hr (fun h => hyw (hp.symm.trans h)) hw
    · exact not_best_ne R hc hu hr hp hy
  · exact R.idle i A s fun p hp hE => he ⟨p, hp, hE⟩

/-- Someone who is sometimes responsible for something. -/
def Active (i : Fin n) : Prop := ∃ A p, Responsible R i A p

/-- An active player has, for each outcome, a worst strategy at avoiding it that
is not universal. This is where regularity is used. -/
theorem has_vote (h3 : Three X) (hc : Complete R) (hu : Uniform R) (hreg : Regular R)
    {i} (hi : Active R i) (x : X) :
    ∃ s, R.best i (fun o => ¬ o = x) s ∧ ¬ Universal R i s := by
  obtain ⟨s, hs⟩ := R.worst_exists i x
  refine ⟨s, hreg _ _ _ hs, fun huniv => ?_⟩
  have hflat := R.flat i _ s (universal_best R hc hu huniv _) hs
  obtain ⟨A, p, hr⟩ := hi
  by_cases hp : π p = x
  · obtain ⟨z, hz, _⟩ := third h3 x x
    have hz' : x ≠ z := fun h => hz h.symm
    exact (full R hc hu hr (proper_eq hz') hp).2 (hflat (p i)).1
  · exact not_best_ne R hc hu hr hp (hreg _ _ _ (hflat (p i)).2)

/-- A vote for each outcome, for every active player. -/
structure Votes where
  vote : ∀ i, Active R i → X → S i
  best : ∀ i hi x, R.best i (fun o => ¬ o = x) (vote i hi x)
  plain : ∀ i hi x, ¬ Universal R i (vote i hi x)

variable {R}

/-- `p` has every active player voting, as `f` says. -/
def Voting (V : Votes R) (f : Fin n → X) (p : Play S) : Prop :=
  ∀ i (hi : Active R i), p i = V.vote i hi (f i)

/-- The outcome is one that was voted for. -/
theorem winner (V : Votes R) (h3 : Three X) (hc : Complete R) (hu : Uniform R)
    {f p} (hv : Voting V f p) : ∃ i, Active R i ∧ f i = π p := by
  obtain ⟨z, hz, _⟩ := third h3 (π p) (π p)
  have hz' : π p ≠ z := fun h => hz h.symm
  obtain ⟨i, hr⟩ := hc p _ (proper_eq hz') rfl
  have hi : Active R i := ⟨_, _, hr⟩
  refine ⟨i, hi, Classical.byContradiction fun hne => ?_⟩
  exact not_best_ne R hc hu hr (fun h => hne h.symm) (hv i hi ▸ V.best i hi (f i))

/-- Leaving a losing vote can only hand the outcome to what was voted for. -/
theorem deviate (V : Votes R) (hc : Complete R) (hu : Uniform R) {j} (hj : Active R j)
    {y : X} {p : Play S} (hp : p j = V.vote j hj y) (hy : π p ≠ y) (s : S j) :
    π (set p j s) = π p ∨ π (set p j s) = y := by
  apply Classical.byContradiction
  intro h
  have h1 : π (set p j s) ≠ π p := fun e => h (.inl e)
  have h2 : π (set p j s) ≠ y := fun e => h (.inr e)
  have heff : Effective π j (fun o => ¬ o = π (set p j s)) p := by
    refine ⟨fun _ => True, trivial, fun q hq => ?_, fun hf => ?_⟩
    · have : q = p := funext fun i => hq i trivial
      rw [this]
      exact fun e => h1 e.symm
    · exact hf (set p j s) (fun i hi => set_other p s hi.2) rfl
  have hb : R.best j (fun o => ¬ o = π (set p j s)) (p j) := by
    apply Classical.byContradiction
    intro hb
    exact not_best_ne R hc hu (A := fun o => ¬ o = π (set p j s)) ⟨heff, hb⟩ hy
      (hp ▸ V.best j hj y)
  exact V.plain j hj y ⟨_, _, h2, hp ▸ hb, V.best j hj y⟩

/-- **A losing voter can do anything without changing the outcome.** -/
theorem loser (V : Votes R) (h3 : Three X) (hc : Complete R) (hu : Uniform R) {j}
    (hj : Active R j) {y : X} {p : Play S} (hp : p j = V.vote j hj y) (hy : π p ≠ y)
    (s : S j) : π (set p j s) = π p := by
  obtain ⟨v, hvx, hvy⟩ := third h3 (π p) y
  have hq : π (set p j (V.vote j hj v)) = π p := by
    refine (deviate V hc hu hj hp hy _).resolve_right fun h => ?_
    have hback : set (set p j (V.vote j hj v)) j (p j) = p := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · rw [set_other _ _ hi, set_other _ _ hi]
    have := deviate V hc hu hj (p := set p j (V.vote j hj v)) (y := v) (by simp)
      (fun e => hvy (e.symm.trans h)) (p j)
    rw [hback, h] at this
    rcases this with e | e
    · exact hy e
    · exact hvx e.symm
  have h1 := deviate V hc hu hj hp hy s
  have h2 := deviate V hc hu hj (p := set p j (V.vote j hj v)) (y := v) (by simp)
    (fun e => hvx (e.symm.trans hq)) s
  have hset : set (set p j (V.vote j hj v)) j s = set p j s := by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [set_other _ _ hi, set_other _ _ hi, set_other _ _ hi]
  rw [hset, hq] at h2
  rcases h1 with e | e
  · exact e
  rcases h2 with e' | e'
  · exact e'
  · exact absurd (e'.symm.trans e) hvy

/-- With the passive playing as in `u`, the votes of `K` for `x` settle `x`. -/
def Wins (V : Votes R) (u : Play S) (K : Fin n → Prop) (x : X) : Prop :=
  (∀ i, K i → Active R i) ∧ ∀ q : Play S, (∀ i, ¬ Active R i → q i = u i) →
    (∀ i (hi : Active R i), K i → q i = V.vote i hi x) → π q = x

/-- The voters for the outcome win it. -/
theorem winners_win (V : Votes R) (h3 : Three X) (hc : Complete R) (hu : Uniform R)
    {f p} (hv : Voting V f p) : Wins V p (fun i => Active R i ∧ f i = π p) (π p) := by
  refine ⟨fun i h => h.1, fun q hq hK => ?_⟩
  -- change the losers from `p` to `q`, one at a time
  have key : ∀ k, k ≤ n →
      π (fun i => if i.val < k then q i else p i) = π p := by
    intro k
    induction k with
    | zero => intro _; congr 1
    | succ k ih =>
      intro hk
      have ih := ih (Nat.le_of_succ_le hk)
      let j : Fin n := ⟨k, hk⟩
      let r : Play S := fun i => if i.val < k then q i else p i
      have hr : π r = π p := ih
      have hstep : (fun i => if i.val < k + 1 then q i else p i) = set r j (q j) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [j]
        · have : i.val ≠ k := fun h => hi (Fin.ext h)
          rw [set_other _ _ hi]
          have : (i.val < k + 1) = (i.val < k) := by
            apply propext; omega
          simp [r, this]
      have hrj : r j = p j := by simp [r, j]
      rw [hstep]
      by_cases hsame : q j = p j
      · have : set r j (q j) = r := by
          funext i
          by_cases hi : i = j
          · subst hi; rw [set_self, hrj, hsame]
          · rw [set_other _ _ hi]
        rw [this, hr]
      · have hj : Active R j := Classical.byContradiction fun h => hsame (hq j h)
        have hlose : f j ≠ π p := fun h =>
          hsame (by rw [hK j hj ⟨hj, h⟩, hv j hj, h])
        rw [loser V h3 hc hu hj (y := f j) (hrj.trans (hv j hj))
          (fun h => hlose (h.symm.trans hr)), hr]
  have := key n (Nat.le_refl n)
  simpa using this

/-- The play in which the passive follow `u` and the active vote as `f` says. -/
noncomputable def ballot (V : Votes R) (u : Play S) (f : Fin n → X) : Play S :=
  fun i => if h : Active R i then V.vote i h (f i) else u i

theorem ballot_voting (V : Votes R) (u f) : Voting V f (ballot V u f) :=
  fun i hi => by simp [ballot, hi]

theorem ballot_passive (V : Votes R) (u f) :
    ∀ i, ¬ Active R i → ballot V u f i = u i :=
  fun i hi => by simp [ballot, hi]

theorem ballot_wins (V : Votes R) (h3 : Three X) (hc : Complete R) (hu : Uniform R)
    (u f) : Wins V u (fun i => Active R i ∧ f i = π (ballot V u f)) (π (ballot V u f)) := by
  have h := winners_win V h3 hc hu (ballot_voting V u f)
  refine ⟨h.1, fun q hq hK => h.2 q (fun i hi => ?_) hK⟩
  rw [hq i hi, ballot_passive V u f i hi]

theorem disjoint_wins (V : Votes R) (u : Play S) {K L x y} (hK : Wins V u K x)
    (hL : Wins V u L y) (hd : ∀ i, K i → ¬ L i) : x = y := by
  let q := ballot V u (fun i => if K i then x else y)
  have h1 : π q = x := hK.2 q (ballot_passive V u _) fun i hi hk => by
    simp [q, ballot, hi, hk]
  have h2 : π q = y := hL.2 q (ballot_passive V u _) fun i hi hl => by
    have : ¬ K i := fun hk => hd i hk hl
    simp [q, ballot, hi, this]
  exact h1.symm.trans h2

/-- How many players are in `K`. -/
noncomputable def size (K : Fin n → Prop) : Nat := (List.finRange n).countP fun i => decide (K i)

theorem size_lt {K L : Fin n → Prop} (h : ∀ i, L i → K i) {j} (hj : K j) (hj' : ¬ L j) :
    size L < size K := by
  have aux : ∀ l : List (Fin n), j ∈ l →
      l.countP (fun i => decide (L i)) < l.countP (fun i => decide (K i)) := by
    intro l
    have mono : ∀ l : List (Fin n),
        l.countP (fun i => decide (L i)) ≤ l.countP (fun i => decide (K i)) := fun l =>
      List.countP_mono_left fun i _ hi => by simpa using h i (by simpa using hi)
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hm
      rw [List.countP_cons, List.countP_cons]
      rcases List.mem_cons.1 hm with rfl | hm
      · have := mono l
        simp [hj, hj']; omega
      · have := ih hm
        have : (if decide (L a) = true then 1 else 0) ≤ (if decide (K a) = true then 1 else 0) := by
          by_cases ha : L a
          · simp [ha, h a ha]
          · simp [ha]
        omega
  exact aux _ (List.mem_finRange j)

/-- Some one player wins some outcome. -/
theorem one_wins (V : Votes R) (h3 : Three X) (hc : Complete R) (hu : Uniform R)
    (u : Play S) : ∀ (K : Fin n → Prop) (x : X), Wins V u K x →
    ∃ d y, Active R d ∧ Wins V u (· = d) y := by
  intro K
  induction h : size K using Nat.strongRecOn generalizing K with
  | ind m ih =>
    intro x hK
    -- `K` is not empty
    have hne : ∃ d, K d := by
      apply Classical.byContradiction
      intro he
      obtain ⟨y, hy, _⟩ := third h3 x x
      have hw := winner V h3 hc hu (ballot_voting V u (fun _ => y))
      obtain ⟨_, _, hy'⟩ := hw
      have := hK.2 (ballot V u (fun _ => y)) (ballot_passive V u _)
        (fun i _ hk => absurd ⟨i, hk⟩ he)
      exact hy (hy'.trans this)
    obtain ⟨d, hd⟩ := hne
    by_cases hone : ∀ i, K i → i = d
    · refine ⟨d, x, hK.1 d hd, fun i hi => hi ▸ hK.1 d hd, fun q hq hv => ?_⟩
      exact hK.2 q hq fun i hi hk => hv i hi (hone i hk)
    obtain ⟨e, he⟩ := Classical.not_forall.1 hone
    obtain ⟨he, hed⟩ := Classical.not_imp.1 he
    -- split `K` into `d` and the rest, and let everyone else vote a third way
    obtain ⟨y, hyx, _⟩ := third h3 x x
    obtain ⟨z, hzx, hzy⟩ := third h3 x y
    let f : Fin n → X := fun i => if i = d then x else if K i then y else z
    have hwin := ballot_wins V h3 hc hu u f
    obtain ⟨i, _, hi⟩ := winner V h3 hc hu (ballot_voting V u f)
    have hcase : π (ballot V u f) = x ∨ π (ballot V u f) = y ∨ π (ballot V u f) = z := by
      rw [← hi]; simp only [f]; split
      · exact .inl rfl
      split
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    rcases hcase with ho | ho | ho <;> rw [ho] at hwin
    · refine ⟨d, x, hK.1 d hd, fun i hi => hi ▸ hK.1 d hd, fun q hq hv => ?_⟩
      refine hwin.2 q hq fun i hi hk => hv i hi ?_
      have h2 := hk.2
      simp only [f] at h2
      split at h2
      · assumption
      split at h2
      · exact absurd h2 hyx
      · exact absurd h2 hzx
    · have hsub : ∀ i, (Active R i ∧ f i = y) → K i := by
        intro i hi
        have h2 := hi.2
        simp only [f] at h2
        split at h2
        · exact absurd h2.symm hyx
        split at h2
        · assumption
        · exact absurd h2 hzy
      have hdnot : ¬ (Active R d ∧ f d = y) := fun h2 => by
        have := h2.2; simp [f] at this; exact hyx this.symm
      exact ih _ (h ▸ size_lt hsub hd hdnot) _ rfl y hwin
    · refine absurd (disjoint_wins V u hK hwin fun i hk h2 => ?_) (fun e => hzx e.symm)
      have h3' := h2.2
      simp only [f] at h3'
      split at h3'
      · exact hzx h3'.symm
      · exact hzy h3'.symm

/-- Given what the passive do, one player wins every outcome. -/
theorem local_dictator (V : Votes R) (h3 : Three X) (hc : Complete R) (hu : Uniform R)
    (u : Play S) : ∃ d, Active R d ∧ ∀ x, Wins V u (· = d) x := by
  have ⟨a, _⟩ := h3
  have hall : Wins V u (fun i => Active R i ∧ a = π (ballot V u fun _ => a))
      (π (ballot V u fun _ => a)) := ballot_wins V h3 hc hu u (fun _ => a)
  obtain ⟨d, x, hd, hx⟩ := one_wins V h3 hc hu u _ _ hall
  refine ⟨d, hd, fun y => ?_⟩
  by_cases hyx : y = x
  · exact hyx ▸ hx
  obtain ⟨z, hzx, hzy⟩ := third h3 x y
  let f : Fin n → X := fun i => if i = d then y else z
  have hwin := ballot_wins V h3 hc hu u f
  obtain ⟨i, _, hi⟩ := winner V h3 hc hu (ballot_voting V u f)
  have hcase : π (ballot V u f) = y ∨ π (ballot V u f) = z := by
    rw [← hi]; simp only [f]; split
    · exact .inl rfl
    · exact .inr rfl
  rcases hcase with ho | ho <;> rw [ho] at hwin
  · refine ⟨fun i hi => hi ▸ hd, fun q hq hv => hwin.2 q hq fun i hi hk => hv i hi ?_⟩
    have h2 := hk.2
    simp only [f] at h2
    split at h2
    · assumption
    · exact absurd h2 hzy
  · refine absurd (disjoint_wins V u hx hwin fun i hk h2 => ?_) (fun e => hzx e.symm)
    have h4 := h2.2
    simp only [f, hk, ite_true] at h4
    exact hzy h4.symm

/-- **Voids or fragmentation or a dictator**, for any ranking of strategies that
probabilities could give, under the regularity assumption as stated. -/
theorem dictatorial (R : Ranking π) (h3 : Three X) (hreg : Regular R) (hc : Complete R)
    (hu : Uniform R) : Dictatorial π := by
  have hv := fun i (hi : Active R i) (x : X) => has_vote R h3 hc hu hreg hi x
  let V : Votes R :=
    { vote := fun i hi x => Classical.choose (hv i hi x)
      best := fun i hi x => (Classical.choose_spec (hv i hi x)).1
      plain := fun i hi x => (Classical.choose_spec (hv i hi x)).2 }
  -- any play will do to fix the passive; one exists as soon as votes do
  have hex : ∀ u : Play S, Dictatorial π := by
    intro u0
    obtain ⟨d, hd, hdw⟩ := local_dictator V h3 hc hu u0
    refine ⟨d, fun x => ⟨V.vote d hd x, fun p hp => ?_⟩⟩
    obtain ⟨e, he, hew⟩ := local_dictator V h3 hc hu p
    -- the dictator does not depend on what the passive do
    have hde : e = d := by
      apply Classical.byContradiction
      intro hne
      obtain ⟨y, hyx, _⟩ := third h3 x x
      obtain ⟨z, hzx, hzy⟩ := third h3 x y
      let f : Fin n → X := fun i => if i = e then y else x
      have hu0 : π (ballot V u0 f) = x := (hdw x).2 _ (ballot_passive V u0 f)
        fun i hi h => by subst h; simp [ballot, hi, f, Ne.symm hne]
      have hup : π (ballot V p f) = y := (hew y).2 _ (ballot_passive V p f)
        fun i hi h => by subst h; simp [ballot, hi, f]
      -- at `p`, only `e` voted for the outcome, so `e` is responsible
      have hnb : ∀ w, y ≠ w → ¬ R.best e (fun o => ¬ o = w) (V.vote e he y) := by
        intro w hw
        obtain ⟨i, hr⟩ := hc (ballot V p f) _ (proper_eq hyx) hup
        have hi : Active R i := ⟨_, _, hr⟩
        have hie : i = e := by
          apply Classical.byContradiction
          intro hie
          have := not_best_ne R hc hu hr (w := x) (by rw [hup]; exact hyx)
          apply this
          have hb : ballot V p f i = V.vote i hi x := by simp [ballot, hi, f, hie]
          exact hb ▸ V.best i hi x
        subst hie
        have := not_best_ne R hc hu hr (w := w) (by rw [hup]; exact hw)
        have hb : ballot V p f i = V.vote i hi y := by simp [ballot, hi, f]
        rwa [hb] at this
      -- at `u0` the outcome is `x`, and `e` is effective for “not `z`”
      have heff : Effective π e (fun o => ¬ o = z) (ballot V u0 f) := by
        refine ⟨Active R, he, fun q hq => ?_, fun hf => ?_⟩
        · obtain ⟨c, hc', hcw⟩ := local_dictator V h3 hc hu q
          have : π q = f c := (hcw (f c)).2 q (fun _ _ => rfl) fun i hi h => by
            subst h; rw [hq i hi]; simp [ballot, hi]
          rw [this]
          simp only [f]
          split
          · exact fun h => hzy h.symm
          · exact fun h => hzx h.symm
        · let g : Fin n → X := fun i => if i = e then z else f i
          have : π (ballot V p g) = z := (hew z).2 _ (ballot_passive V p g)
            fun i hi h => by subst h; simp [ballot, hi, g]
          -- under `p` the dictator `e` can still vote `z`
          let q : Play S := fun i => if h : Active R i then V.vote i h (g i) else p i
          have hq : q = ballot V p g := rfl
          refine hf q (fun i hi => ?_) (hq ▸ this)
          have hie : i ≠ e := hi.2
          simp [q, ballot, hi.1, g, hie]
      have hnot : ¬ R.best e (fun o => ¬ o = z) (ballot V u0 f e) := by
        have hb : ballot V u0 f e = V.vote e he y := by simp [ballot, he, f]
        rw [hb]; exact hnb z (fun h => hzy h.symm)
      have := not_best_ne R hc hu (A := fun o => ¬ o = z) ⟨heff, hnot⟩ (w := y)
        (by rw [hu0]; exact Ne.symm hyx)
      apply this
      have hb : ballot V u0 f e = V.vote e he y := by simp [ballot, he, f]
      exact hb ▸ V.best e he y
    subst hde
    exact (hew x).2 p (fun _ _ => rfl) fun i hi h => by subst h; exact hp
  by_cases hplay : Nonempty (Play S)
  · exact hplay.elim hex
  · -- with no play at all, some player has no strategy, but each has a worst one
    obtain ⟨a, _⟩ := h3
    exact absurd ⟨fun i => Classical.choose (R.worst_exists i a)⟩ hplay

end Responsibility.Hands
