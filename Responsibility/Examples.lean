import Responsibility.Hands

/-! What the theorem in `Hands.lean` needs: its premises come from
probabilities, they can all be true together, two outcomes are not enough, and
regularity cannot be left out on the strength of the other properties used. -/

namespace Responsibility.Hands

open Classical

variable {n : Nat} {S : Fin n → Type} {X : Type} {π : Play S → X}

/-- Best and worst strategies according to any avoidance potential that is
greatest for a strategy never effective. -/
def ofPotential {α : Type} [LE α] (le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c)
    (ρ : ∀ i, (X → Prop) → S i → α)
    (worst_exists : ∀ i (x : X), ∃ s, ∀ t, ρ i (· = x) s ≤ ρ i (· = x) t)
    (idle : ∀ i A s, (∀ p : Play S, p i = s → ¬ Effective π i A p) → ∀ t, ρ i A t ≤ ρ i A s) :
    Ranking π where
  best i A s := ∀ t, ρ i A t ≤ ρ i A s
  worst i A s := ∀ t, ρ i A s ≤ ρ i A t
  worst_exists := worst_exists
  flat _ _ _ hb hw _ :=
    ⟨fun u => le_trans _ _ _ (hb u) (hw _), fun u => le_trans _ _ _ (hb _) (hw u)⟩
  idle := idle

/-- The avoidance potential of the paper: the weight of the plays of the others
in which `i` is not effective. A list with repetitions gives any rational
probabilities. -/
noncomputable def chance (π : Play S → X) (W : Fin n → List (Play S))
    (i : Fin n) (A : X → Prop) (s : S i) : Nat :=
  (W i).countP fun q => decide (¬ Effective π i A (set q i s))

/-- A strategy never effective has the greatest potential there is, so `chance`
meets the condition `ofPotential` asks for. -/
theorem chance_idle (W : Fin n → List (Play S)) (i : Fin n) (A : X → Prop) (s : S i)
    (h : ∀ p : Play S, p i = s → ¬ Effective π i A p) (t : S i) :
    chance π W i A t ≤ chance π W i A s := by
  have : chance π W i A s = (W i).length := by
    refine List.countP_eq_length.2 fun q _ => ?_
    simpa using h _ (set_self q i s)
  rw [this]
  exact List.countP_le_length

/-! ### The premises can all be true: one player who simply chooses -/

namespace Chooser

def game : Play (fun _ : Fin 1 => Fin 3) → Fin 3 := fun p => p 0

noncomputable def pot (_ : Fin 1) (A : Fin 3 → Prop) (s : Fin 3) : Nat := if A s then 0 else 1

theorem effective_iff (i : Fin 1) (A : Fin 3 → Prop) (p) :
    Effective game i A p ↔ A (p 0) ∧ Proper A := by
  constructor
  · exact fun h => ⟨effective_mem h, effective_proper h⟩
  · rintro ⟨hp, _, y, hy⟩
    refine ⟨fun _ => True, trivial, fun q hq => ?_, fun hf => hy ?_⟩
    · simpa [game, hq 0 trivial] using hp
    · exact hf (fun _ => y) fun j hj => absurd (Subsingleton.elim j i) hj.2

noncomputable def ranking : Ranking game :=
  ofPotential (fun _ _ _ => Nat.le_trans) pot
    (fun _ x => ⟨x, fun t => by simp [pot]⟩)
    (fun i A s h t => by
      by_cases hs : A s
      · have hall : ∀ y, A y := fun y => Classical.byContradiction fun hy =>
          h (fun _ => s) rfl ((effective_iff i A _).2 ⟨hs, ⟨s, hs⟩, y, hy⟩)
        simp [pot, hs, hall t]
      · simp [pot, hs]; split <;> omega)

theorem responsible_iff (i : Fin 1) {A : Fin 3 → Prop} (hA : Proper A) (p) :
    Responsible ranking i A p ↔ A (p 0) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  constructor
  · exact fun h => effective_mem h.1
  · intro h
    refine ⟨(effective_iff 0 A p).2 ⟨h, hA⟩, fun hb => ?_⟩
    obtain ⟨y, hy⟩ := hA.2
    have := hb y
    simp [pot, h, hy] at this

theorem premises : Three (Fin 3) ∧ Regular ranking ∧ Complete ranking ∧ Uniform ranking := by
  refine ⟨⟨0, 1, 2, by decide, by decide, by decide⟩, fun i A s hw t => ?_,
    fun p A hA hm => ⟨0, (responsible_iff 0 hA p).2 hm⟩,
    fun p i j A B hA hB h _ => (responsible_iff j hA p).2 ((responsible_iff i hA p).1 h)⟩
  by_cases hs : A s
  · simp [pot, hs]; split <;> omega
  · have := hw t
    simp only [pot, hs, ite_false] at this ⊢
    by_cases ht : A t
    · simp [ht] at this
    · simp [ht]

end Chooser

/-! ### Two outcomes are not enough: unanimity -/

namespace Unanimity

abbrev Two : Fin 2 → Type := fun _ => Bool

def game : Play Two → Bool := fun p => p 0 && p 1

theorem game_true (p : Play Two) : game p = true ↔ ∀ j, p j = true := by
  simp [game, Fin.forall_fin_two]

/-- Voting yes is a needed part of the outcome exactly when the motion passes,
and voting no exactly when one does it. -/
theorem effective_true (i : Fin 2) (p : Play Two) :
    Effective game i (· = true) p ↔ game p = true := by
  refine ⟨effective_mem, fun h => ⟨fun _ => True, trivial, fun q hq => ?_, fun hf => ?_⟩⟩
  · have : q = p := funext fun j => hq j trivial
    rw [this]; exact h
  · have h1 := hf (set p i false) fun j hj => set_other _ _ hj.2
    have h2 := (game_true _).1 h1 i
    rw [set_self] at h2
    exact Bool.noConfusion h2

theorem effective_false (i : Fin 2) (p : Play Two) :
    Effective game i (· = false) p ↔ p i = false := by
  constructor
  · rintro ⟨T, _, hf, hn⟩
    apply Classical.byContradiction
    intro hpi
    have hpi : p i = true := by simpa using hpi
    apply hn
    intro q hq
    have h1 : game (set q i (p i)) = false := hf _ fun j hj => by
      by_cases h : j = i
      · subst h; simp
      · rw [set_other _ _ h]; exact hq j ⟨hj, h⟩
    apply Classical.byContradiction
    intro hq1
    have hall := (game_true q).1 (by simpa using hq1)
    have : game (set q i (p i)) = true := (game_true _).2 fun j => by
      by_cases h : j = i
      · subst h; simp [hpi]
      · rw [set_other _ _ h]; exact hall j
    rw [this] at h1
    exact Bool.noConfusion h1
  · intro h
    refine ⟨(· = i), rfl, fun q hq => ?_, fun hf => ?_⟩
    · have hqi : q i = false := (hq i rfl).trans h
      apply Classical.byContradiction
      intro hc
      have := (game_true q).1 (by simpa using hc) i
      rw [hqi] at this
      exact Bool.noConfusion this
    · have h1 : game (fun _ => true) = false := hf _ fun j hj => absurd hj.1 hj.2
      simp [game] at h1

/-- Each thinks the other as likely to vote one way as the other. -/
def belief : Fin 2 → List (Play Two) := fun _ => [fun _ => false, fun _ => true]

theorem proper_bool (A : Bool → Prop) (hA : Proper A) : A = (· = true) ∨ A = (· = false) := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hA
  cases x <;> cases y <;> first
    | exact absurd hx hy
    | (left; funext o; cases o <;> simp [hx, hy]; done)
    | (right; funext o; cases o <;> simp [hx, hy]; done)

theorem potential_true (i : Fin 2) (s : Bool) :
    chance game belief i (· = true) s = if s then 1 else 2 := by
  have h : ∀ q : Play Two, (Effective game i (· = true) (set q i s)) ↔
      s = true ∧ ∀ j, j ≠ i → q j = true := by
    intro q
    rw [effective_true, game_true]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j hj => ?_⟩
      have := h j
      rwa [set_other _ _ hj] at this
    · rintro ⟨hs, hq⟩ j
      by_cases hj : j = i
      · subst hj; simpa using hs
      · rw [set_other _ _ hj]; exact hq j hj
  have h01 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by omega
  rcases h01 i with rfl | rfl <;> cases s <;>
    simp [chance, belief, h, Fin.forall_fin_two]

theorem potential_false (i : Fin 2) (s : Bool) :
    chance game belief i (· = false) s = if s then 2 else 0 := by
  cases s <;> simp [chance, belief, effective_false]

theorem never {i : Fin 2} {A : Bool → Prop} (hA : ¬ Proper A) (p : Play Two) :
    ¬ Effective game i A p := fun h => hA (effective_proper h)

theorem potential_flat (i : Fin 2) {A : Bool → Prop} (hA : ¬ Proper A) (s : Bool) :
    chance game belief i A s = 2 := by
  simp [chance, never hA, belief]

noncomputable def ranking : Ranking game :=
  ofPotential (fun _ _ _ => Nat.le_trans) (chance game belief)
    (fun i x => by
      cases x
      · exact ⟨false, fun t => by rw [potential_false, potential_false]; simp⟩
      · exact ⟨true, fun t => by rw [potential_true, potential_true]; cases t <;> simp⟩)
    (chance_idle belief)

theorem responsible_true (i : Fin 2) (p : Play Two) :
    Responsible ranking i (· = true) p ↔ game p = true := by
  refine ⟨fun h => effective_mem h.1, fun h => ⟨(effective_true i p).2 h, fun hb => ?_⟩⟩
  have hpi := (game_true p).1 h i
  have := hb false
  rw [potential_true, potential_true, hpi] at this
  simp at this

theorem responsible_false (i : Fin 2) (p : Play Two) :
    Responsible ranking i (· = false) p ↔ p i = false := by
  refine ⟨fun h => (effective_false i p).1 h.1, fun h => ⟨(effective_false i p).2 h, fun hb => ?_⟩⟩
  have := hb true
  rw [potential_false, potential_false, h] at this
  simp at this

theorem regular : Regular ranking := by
  intro i A s hw t
  by_cases hA : Proper A
  · rcases proper_bool A hA with rfl | rfl
    · have e : (fun o : Bool => ¬ (o = true)) = (· = false) := by funext o; cases o <;> simp
      have h := hw true
      rw [potential_true, potential_true] at h
      rw [e, potential_false, potential_false]
      cases s
      · simp at h
      · cases t <;> simp
    · have e : (fun o : Bool => ¬ (o = false)) = (· = true) := by funext o; cases o <;> simp
      have h := hw false
      rw [potential_false, potential_false] at h
      rw [e, potential_true, potential_true]
      cases s
      · cases t <;> simp
      · simp at h
  · have : ¬ Proper (fun o => ¬ A o) := fun h => by
      obtain ⟨⟨x, hx⟩, y, hy⟩ := h
      exact hA ⟨⟨y, Classical.not_not.1 hy⟩, x, hx⟩
    rw [potential_flat i this, potential_flat i this]
    exact Nat.le_refl _

theorem complete : Complete ranking := by
  intro p A hA hm
  rcases proper_bool A hA with rfl | rfl
  · exact ⟨0, (responsible_true 0 p).2 hm⟩
  · have : ∃ j, p j = false := Classical.byContradiction fun h => by
      have : game p = true := (game_true p).2 fun j => by
        have := fun hj => h ⟨j, hj⟩
        simpa using this
      rw [this] at hm
      exact Bool.noConfusion hm
    obtain ⟨j, hj⟩ := this
    exact ⟨j, (responsible_false j p).2 hj⟩

theorem uniform : Uniform ranking := by
  intro p i j A B hA hB hi hj
  rcases proper_bool A hA with rfl | rfl <;> rcases proper_bool B hB with rfl | rfl
  · exact (responsible_true j p).2 ((responsible_true i p).1 hi)
  · have h1 := (game_true p).1 ((responsible_true i p).1 hi) j
    rw [(responsible_false j p).1 hj] at h1
    exact Bool.noConfusion h1
  · have h1 := (game_true p).1 ((responsible_true j p).1 hj) i
    rw [(responsible_false i p).1 hi] at h1
    exact Bool.noConfusion h1
  · exact hj

theorem not_dictatorial : ¬ Dictatorial game := by
  rintro ⟨i, h⟩
  obtain ⟨s, hs⟩ := h true
  have h01 : ∀ j : Fin 2, ∃ k, k ≠ j := by
    intro j
    by_cases hj : j = 0
    · exact ⟨1, by subst hj; decide⟩
    · exact ⟨0, fun h => hj h.symm⟩
  obtain ⟨k, hk⟩ := h01 i
  have := hs (set (fun _ => false) i s) (set_self _ _ _)
  have := (game_true _).1 this k
  rw [set_other _ _ hk] at this
  exact Bool.noConfusion this

/-- **With two outcomes there are no voids, no fragmentation and no dictator.** -/
theorem two_outcomes : Regular ranking ∧ Complete ranking ∧ Uniform ranking ∧
    ¬ Dictatorial game :=
  ⟨regular, complete, uniform, not_dictatorial⟩

end Unanimity

end Responsibility.Hands
