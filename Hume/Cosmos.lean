import Hume.Dialogues

/-! *Dialogues* Parts VI to IX (Gutenberg 4583, lines 1481-2217).

Philo's other cosmogonies and Demea's argument a priori, as models: the world is
more like an animal than a machine, if likeness is counted over some features; in a
finite stock of matter every arrangement recurs; what persists is what can subsist,
so the appearance of art is no sign of art; the parts of a chain explained, the
whole not chosen; and a regularity that looks designed and is necessary (the digits
of the multiples of nine). -/

namespace Hume.Cos

/-! #### Which thing is the world most like (Parts VI and VII) -/

/-- Features: the parts are fitted to ends; the thing maintains and repairs itself;
it reproduces; its parts act in sympathy; it was built by an outside maker; it has
organs of sense; it has a seat of thought. (`Hume.D.sim` counts agreements.) -/
def cosmos : List Bool := [true, true, false, true, false, false, false]
def machine : List Bool := [true, false, false, false, true, false, false]
def animal : List Bool := [true, true, true, true, false, true, true]
def vegetable : List Bool := [true, true, true, false, false, false, false]

/-- Counting the first five features, the world is likelier an animal than a machine,
Philo's point: "the inference seems juster in favour of the ancient than the modern
theory". -/
def firstFive (l : List Bool) : List Bool := l.take 5

theorem animal_beats_machine :
    Hume.D.sim (firstFive animal) (firstFive cosmos) >
      Hume.D.sim (firstFive machine) (firstFive cosmos) := by decide

/-- Cleanthes's reply adds two features the world lacks, organs of sense and a seat
of thought. Over all seven, the vegetable is nearest, and the machine
still last or tied. The ranking depends on which features are counted. That choice is
what neither Philo nor Cleanthes can ground in the likeness itself. -/
theorem vegetable_beats_animal_on_seven :
    Hume.D.sim animal cosmos < Hume.D.sim vegetable cosmos := by decide

theorem ranking_depends_on_features :
    (Hume.D.sim (firstFive machine) (firstFive cosmos) <
        Hume.D.sim (firstFive animal) (firstFive cosmos)) ∧
    (Hume.D.sim animal cosmos < Hume.D.sim vegetable cosmos) := by decide

/-! #### Recurrence in a finite stock of matter (Part VIII) -/

/-- Any run of `n + 1` states drawn from `n` possible states repeats one. -/
theorem recurrence (n : Nat) (s : Nat → Nat) (h : ∀ i, s i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ s i = s j := by
  apply Classical.byContradiction
  intro hne
  have nodup : ((List.range (n + 1)).map s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (@List.pairwise_lt_range (n + 1))
    intro a b ha hb hab heq
    have ha' := List.mem_range.1 ha
    have hb' := List.mem_range.1 hb
    exact hne ⟨a, b, hab, by omega, heq⟩
  have sub : (List.range (n + 1)).map s ⊆ List.range n := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (h i)
  have := List.Nodup.length_le_of_subset nodup sub
  simp at this
  omega

/-- So with finitely many arrangements of the matter, whatever the dynamics, within
`n + 1` steps some arrangement has occurred before: Philo's "every possible order or
position must be tried". (It does not give that every arrangement is reached, which
needs the dynamics to range over all of them.) -/
theorem some_arrangement_recurs (n : Nat) (s : Nat → Nat) (h : ∀ i, s i < n) :
    ∃ i j, i < j ∧ s i = s j :=
  let ⟨i, j, hij, _, e⟩ := recurrence n s h
  ⟨i, j, hij, e⟩

/-! #### What persists (Part VIII) -/

/-- Forms of matter: whether its parts are adjusted so that it subsists, and how many
conveniences beyond what subsistence needs it has. -/
structure Form where
  adjusted : Bool
  extras : Nat

/-- Whatever forms a blind process produces, those that remain are adjusted: "the
matter of which it is composed is again set loose". -/
def survivors (fs : List Form) : List Form := fs.filter (·.adjusted)

theorem every_survivor_is_adjusted (fs : List Form) : ∀ f ∈ survivors fs, f.adjusted = true := by
  intro f hf; simpa [survivors] using (List.mem_filter.1 hf).2

/-- So adjustment cannot count in favour of design: it is observed on both
hypotheses with likelihood one. By `Hume.D.equal_likelihood_moves_nothing` the odds
stand. -/
theorem adjustment_moves_nothing (pd ps : Nat) :
    Hume.D.weightMind pd 1 ≤ Hume.D.weightMind ps 1 ↔ pd ≤ ps :=
  Hume.D.equal_likelihood_moves_nothing pd ps 1 (by decide)

/-- Cleanthes's reply is about extras: a survivor needs no camel. If each extra
turns up with probability one half on selection and with certainty on design, three
extras make the likelihood an eighth against one, and the weight goes to design. -/
theorem extras_favour_design (p : Nat) (hp : 0 < p) :
    Hume.D.weightMind p 1 < Hume.D.weightMind p 8 :=
  Hume.D.likelihood_breaks_tie p 8 1 hp (by decide)

/-! #### The chain and the whole (Part IX) -/

/-- A chain of events each caused by the one before. -/
def Chain (c : Nat → Nat) : Prop := ∀ n, c (n + 1) = c n + 1

/-- Each part of each chain is explained by the one before. Two different chains
are both fully explained part by part. So the explanation of the parts does not say
which chain exists: Demea's "why this particular succession and not any other?". -/
theorem parts_do_not_choose_the_chain :
    ∃ c d : Nat → Nat, Chain c ∧ Chain d ∧ c ≠ d :=
  ⟨fun n => n, fun n => n + 5, fun _ => rfl, fun n => by show n + 1 + 5 = n + 5 + 1; omega, fun h => by
    have := congrFun h 0; simp at this⟩

/-- Given the rule of the chain, its first member fixes the rest, so the one thing
left open about which chain exists is where it starts. Cleanthes's reply, that "the
uniting of these parts into a whole is performed by an arbitrary act of the mind",
is right only if that needs no further answer (the principle of sufficient reason
for the whole), which is a premise. -/
theorem chain_fixed_by_its_first_member (c : Nat → Nat) (hc : Chain c) (n : Nat) :
    c n = c 0 + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hc, ih]; omega

/-! #### A regularity that looks designed -/

/-- Sum of the decimal digits (with fuel, so that it computes). -/
def digitSumAux : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n < 10 then n else digitSumAux f (n / 10) + n % 10

def digitSum (n : Nat) : Nat := digitSumAux n n

/-- Philo's example: the digits of the multiples of nine add up to a multiple of nine.
"To a superficial observer, so wonderful a regularity may be admired as the effect
either of chance or design; but a skilful algebraist immediately concludes it to be
the work of necessity." Checked for the first 112 multiples. -/
theorem digits_of_nines : ∀ n, n < 112 → digitSum (9 * n) % 9 = 0 := by decide

end Hume.Cos
