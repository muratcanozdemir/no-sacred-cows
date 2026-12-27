/-! *Summa Theologiae* I, q.2, a.3 (tr. Fathers of the English Dominican
Province): the Five Ways. -/

namespace Aquinas
variable {α : Type} (c : α → α → Prop)

/-! ### The first way: motion -/

/-- `act x F`, `pot x F`: `x` is actually, or potentially, `F`. "It is not
possible that the same thing should be at once in actuality and potentiality in
the same respect." -/
def Exclusive {R : Type} (act pot : α → R → Prop) : Prop := ∀ x F, ¬ (act x F ∧ pot x F)

/-- "Nothing can be reduced from potentiality to actuality, except by something
in a state of actuality": the mover is actually what the moved is potentially. -/
def MoverHasIt {R : Type} (c : α → α → Prop) (F : R) (act pot : α → R → Prop) : Prop :=
  ∀ y x, c y x → act y F ∧ pot x F

theorem nothing_moves_itself {R : Type} (F : R) (act pot : α → R → Prop)
    (e : Exclusive act pot) (m : MoverHasIt c F act pot) (x : α) : ¬ c x x :=
  fun h => e x F (m x x h)

/-- If the mover need only be able to produce `F`, not have it, as with what
Aquinas elsewhere calls a cause of a higher order, self-motion is not excluded. -/
theorem self_motion_not_excluded :
    ∃ (c : Unit → Unit → Prop) (act pot : Unit → Unit → Prop),
      Exclusive act pot ∧ c () () ∧ pot () () ∧ ¬ act () () :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ _ => True, fun _ _ h => h.1,
    trivial, trivial, id⟩

/-! ### The series of movers and of efficient causes -/

/-- Has a cause that moves or produces it. -/
def Caused (x : α) : Prop := ∃ y, c y x

def First (x : α) : Prop := ¬ Caused c x

/-- "Subsequent movers move only inasmuch as they are put in motion by the first
mover": whatever is at work has its work from a first, at some finite remove. -/
inductive Derived : α → Prop
  | first {x} : First c x → Derived x
  | from_ {x y} : c y x → Derived y → Derived x

/-- "Therefore it is necessary to arrive at a first mover." -/
theorem arrive_at_first (x : α) (h : Derived c x) : ∃ y, First c y := by
  induction h with
  | first f => exact ⟨_, f⟩
  | from_ _ _ ih => exact ih

/-- The premise does the work. An endless series, each moved by the one before:
no first, and every member has its mover. -/
theorem series_needs_derivation :
    ∃ c : Nat → Nat → Prop, (∀ x, ¬ c x x) ∧ (∀ x, Caused c x) ∧ ¬ ∃ y, First c y :=
  ⟨fun y x => y = x + 1, fun x h => by simp at h, fun x => ⟨x + 1, rfl⟩,
    fun ⟨y, h⟩ => h ⟨y + 1, rfl⟩⟩

/-- Where each has at most one mover, a series that ends in a first is one that
is well founded, and conversely:
"cannot go on to infinity" is the premise and not a consequence of "subsequent
movers move only as moved". -/
theorem derived_iff_acc (one : ∀ x y z, c y x → c z x → y = z) (x : α) :
    Derived c x ↔ Acc c x := by
  constructor
  · intro h
    induction h with
    | first f => exact ⟨_, fun y hy => absurd ⟨y, hy⟩ f⟩
    | from_ e _ ih => exact ⟨_, fun y hy => one _ _ _ e hy ▸ ih⟩
  · intro h
    induction h with
    | intro x _ ih =>
      by_cases hx : Caused c x
      · obtain ⟨y, hy⟩ := hx
        exact .from_ hy (ih y hy)
      · exact .first hx

/-- "In efficient causes following in order" nothing is its own cause, "for so
it would be prior to itself". -/
theorem no_self_cause (prior : α → α → Prop) (irr : ∀ x, ¬ prior x x)
    (p : ∀ y x, c y x → prior y x) (x : α) : ¬ c x x := fun h => irr x (p x x h)

/-- A first in every series is not one first for all. -/
theorem first_not_unique :
    ∃ c : Bool × Bool → Bool × Bool → Prop, (∀ x, Derived c x) ∧
      ∃ a b, a ≠ b ∧ First c a ∧ First c b := by
  let c : Bool × Bool → Bool × Bool → Prop :=
    fun y x => y.1 = x.1 ∧ y.2 = false ∧ x.2 = true
  have f : ∀ i, First c (i, false) := fun i ⟨_, h⟩ => Bool.noConfusion h.2.2
  refine ⟨c, fun x => ?_, (true, false), (false, false), by decide, f _, f _⟩
  obtain ⟨i, j⟩ := x
  cases j with
  | false => exact .first (f i)
  | true => exact .from_ (y := (i, false)) ⟨rfl, rfl, rfl⟩ (.first (f i))

/-! ### The third way: possibility and necessity -/

section Third
variable {T : Type} (ex : α → T → Prop)

/-- "That which is possible not to be at some time is not." -/
def Perishable : Prop := ∀ x, ∃ t, ¬ ex x t

/-- "At one time there could have been nothing." -/
def SometimeNothing : Prop := ∃ t, ∀ x, ¬ ex x t

/-- **The shift.** Each thing is at some time absent; there is no time when all
are: an endless relay, each lasting two moments. -/
theorem shift_refutes_third_way :
    ∃ ex : Nat → Nat → Prop, Perishable ex ∧ ¬ SometimeNothing ex := by
  refine ⟨fun x t => x = t ∨ x + 1 = t, fun x => ⟨x + 2, by omega⟩, fun ⟨t, h⟩ => ?_⟩
  exact h t (.inl rfl)

/-- With finitely many things, each gone for good after some time, and time
without end, the step does hold. -/
theorem finitely_many_perish (things : List α) (ex : α → Nat → Prop)
    (gone : ∀ x, x ∈ things → ∃ n, ∀ t, n ≤ t → ¬ ex x t) :
    ∃ n, ∀ t, n ≤ t → ∀ x, x ∈ things → ¬ ex x t := by
  induction things with
  | nil => exact ⟨0, fun _ _ x h => by cases h⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := ih (fun x h => gone x (List.mem_cons_of_mem a h))
    obtain ⟨m, hm⟩ := gone a List.mem_cons_self
    refine ⟨n + m, fun t ht x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hm t (by omega)
    · exact hn t (by omega) x hx

/-- "That which does not exist only begins to exist by something already
existing": what is there at a moment had something there the moment before. -/
def FromSomething (ex : α → Nat → Prop) : Prop := ∀ x t, ex x (t + 1) → ∃ y, ex y t

/-- "Thus even now nothing would be in existence", when moments come one after
another. -/
theorem nothing_stays_nothing (ex : α → Nat → Prop) (f : FromSomething ex)
    (t : Nat) (empty : ∀ x, ¬ ex x t) : ∀ n x, ¬ ex x (t + n) := by
  intro n
  induction n with
  | zero => exact empty
  | succ n ih =>
    intro x h
    obtain ⟨y, hy⟩ := f x (t + n) h
    exact ih y hy

/-- With no first moment after the empty one, everything can begin from
something earlier and there still have been nothing. `later t s`: `t` is later
than `s`. Moment `0` is empty and before every other; of the others `n+1` comes
later the smaller `n` is; thing `n` exists from moment `n+1` on. -/
theorem nothing_then_something_not_excluded :
    ∃ (later : Nat → Nat → Prop) (ex : Nat → Nat → Prop),
      (∀ t, ¬ later t t) ∧ (∀ a b d, later a b → later b d → later a d) ∧
      (∀ x, ¬ ex x 0) ∧ (∀ x t, ex x t → later t 0) ∧ (∃ x t, ex x t) ∧
      ∀ x t, ex x t → ∃ y s, later t s ∧ ex y s := by
  refine ⟨fun t s => t ≠ 0 ∧ (s = 0 ∨ t < s), fun x t => t ≠ 0 ∧ t ≤ x + 1,
    fun t h => by omega, fun a b d h k => by omega, fun x h => h.1 rfl,
    fun x t h => ⟨h.1, .inl rfl⟩, ⟨0, 1, by omega, by omega⟩, fun x t h => ?_⟩
  have := h.1
  exact ⟨t, t + 1, ⟨this, .inr (by omega)⟩, by omega, by omega⟩

end Third

/-! ### The fourth way: degrees -/

section Fourth
variable (more : α → α → Prop)

/-- "More and less are predicated of different things, according as they
resemble ... something which is the maximum." -/
def Maximum : Prop := ∃ m : α, ∀ x, ¬ more x m

/-- Comparisons need no maximum. -/
theorem degrees_refutes_maximum : ∃ more : Nat → Nat → Prop,
    (∀ x, ¬ more x x) ∧ (∃ x y, more x y) ∧ ¬ Maximum more :=
  ⟨fun x y => y < x, fun x => Nat.lt_irrefl x, ⟨1, 0, Nat.zero_lt_one⟩,
    fun ⟨m, h⟩ => h (m + 1) (Nat.lt_succ_self m)⟩

/-- Among finitely many there is a greatest; it is the greatest of those there
are, which may be quite modest. -/
theorem finite_has_greatest (g : α → Nat) (a : α) (l : List α) :
    ∃ m ∈ a :: l, ∀ x ∈ a :: l, g x ≤ g m := by
  induction l generalizing a with
  | nil => exact ⟨a, by simp, by simp⟩
  | cons b l ih =>
    obtain ⟨m, hm, h⟩ := ih b
    by_cases hg : g a ≤ g m
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact h x hx
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · exact Nat.le_trans (h x hx) (by omega)

end Fourth

/-! ### The fifth way: ends -/

section Fifth
variable (tends intelligent : α → Prop) (directs : α → α → Prop)

/-- "Whatever lacks intelligence cannot move towards an end, unless it be
directed by some being endowed with knowledge and intelligence." -/
def NeedsDirector : Prop :=
  ∀ x, tends x → ¬ intelligent x → ∃ g, intelligent g ∧ directs g x

theorem some_director (n : NeedsDirector tends intelligent directs) (x : α)
    (t : tends x) (u : ¬ intelligent x) : ∃ g, intelligent g ∧ directs g x :=
  n x t u

/-- A director for each is not a director of all. -/
theorem directors_not_one :
    ∃ (tends intelligent : Bool × Bool → Prop) (directs : Bool × Bool → Bool × Bool → Prop),
      NeedsDirector tends intelligent directs ∧ (∃ x, tends x ∧ ¬ intelligent x) ∧
      ¬ ∃ g, ∀ x, tends x → ¬ intelligent x → directs g x := by
  refine ⟨fun x => x.2 = false, fun x => x.2 = true,
    fun g x => g.1 = x.1 ∧ g.2 = true ∧ x.2 = false,
    fun x t _ => ⟨(x.1, true), rfl, rfl, rfl, t⟩,
    ⟨(true, false), rfl, by decide⟩, fun ⟨g, h⟩ => ?_⟩
  have a := (h (true, false) rfl (by decide)).1
  have b := (h (false, false) rfl (by decide)).1
  exact Bool.noConfusion (a.symm.trans b)

end Fifth

/-! ### "This all men speak of as God" -/

/-- Five conclusions, five different things: the Ways do not say they meet. -/
theorem five_need_identification :
    ∃ w : Fin 5 → Fin 5 → Prop, (∀ i, ∃ x, w i x) ∧ ¬ ∃ x, ∀ i, w i x :=
  ⟨fun i x => x = i, fun i => ⟨i, rfl⟩,
    fun ⟨x, h⟩ => absurd ((h 0).symm.trans (h 1)) (by decide)⟩

end Aquinas
