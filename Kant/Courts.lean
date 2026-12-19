/-! Maxims about what to use when there is not room for all: a court at an hour,
a road, a shop. `choose` says which of `k` places each of `n` agents takes, and a
place serves at most `cap`. -/

namespace Kant.Courts

/-- How many of those in `l` go to place `j`. -/
def load {A P : Type} [BEq P] (choose : A → P) (l : List A) (j : P) : Nat :=
  l.countP fun a => choose a == j

/-- Everyone listed is somewhere, so the loads add to at least their number. -/
theorem length_le_loads {A P : Type} [BEq P] [LawfulBEq P] (choose : A → P) :
    ∀ (places : List P) (l : List A), (∀ a ∈ l, choose a ∈ places) →
      l.length ≤ (places.map (load choose l)).sum
  | [], l, h => by
    cases l with
    | nil => simp
    | cons a _ => exact absurd (h a (List.mem_cons_self ..)) List.not_mem_nil
  | j :: rest, l, h => by
    have split := List.length_eq_countP_add_countP (fun a => choose a == j) (l := l)
    have others := length_le_loads choose rest (l.filter fun a => !(choose a == j)) (by
      intro a ha
      rw [List.mem_filter] at ha
      rcases List.mem_cons.1 (h a ha.1) with e | e
      · simp [e] at ha
      · exact e)
    have smaller : (rest.map (load choose (l.filter fun a => !(choose a == j)))).sum
        ≤ (rest.map (load choose l)).sum := by
      clear others h split
      induction rest with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (List.Sublist.countP_le List.filter_sublist) ih
    have rest_len : l.countP (fun a => decide ¬(choose a == j) = true)
        = (l.filter fun a => !(choose a == j)).length := by
      rw [List.countP_eq_length_filter]
      congr 1
    simp only [List.map_cons, List.sum_cons, load] at *
    omega

theorem sum_le_mul {P : Type} (f : P → Nat) (cap : Nat) :
    ∀ places : List P, (∀ j ∈ places, f j ≤ cap) → (places.map f).sum ≤ places.length * cap
  | [], _ => by simp
  | j :: rest, h => by
    have := sum_le_mul f cap rest fun p hp => h p (List.mem_cons_of_mem _ hp)
    have := h j (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- If no place is overfull, there are no more agents than places hold. -/
theorem room_needed (n k cap : Nat) (choose : Fin n → Fin k)
    (fits : ∀ j, load choose (List.finRange n) j ≤ cap) : n ≤ k * cap := by
  have h := Nat.le_trans
    (length_le_loads choose (List.finRange k) (List.finRange n) fun a _ => List.mem_finRange _)
    (sum_le_mul _ cap _ fun j _ => fits j)
  simpa using h

/-- A maxim that is the same for everyone sends everyone to one place. It works
only if that place holds them all. -/
theorem same_for_all_iff (n k cap : Nat) (j : Fin k) :
    (∀ p, load (fun _ : Fin n => j) (List.finRange n) p ≤ cap) ↔ n ≤ cap := by
  constructor
  · intro h
    have := h j
    simpa [load] using this
  · intro h p
    exact Nat.le_trans List.countP_le_length (by simpa using h)

/-- So where no one place holds all, every such maxim is self-defeating when
universal: the test leaves no way of going at all. -/
theorem every_choice_fails (n k cap : Nat) (crowded : cap < n) :
    ∀ j : Fin k, ¬ ∀ p, load (fun _ : Fin n => j) (List.finRange n) p ≤ cap :=
  fun j h => Nat.not_le.2 crowded ((same_for_all_iff n k cap j).1 h)

/-- Yet there may be room for all, if the maxim may send different agents to
different places. -/
theorem roles_needs_difference :
    ∃ choose : Fin 2 → Fin 2, ∀ p, load choose (List.finRange 2) p ≤ 1 :=
  ⟨id, by decide⟩

end Kant.Courts
