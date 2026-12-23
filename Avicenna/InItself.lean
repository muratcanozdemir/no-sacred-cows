import Avicenna.Basic

/-! # Possible in itself, possible by cause, and causes that coexist

Source for the claims below: Ibn Sina's *Ilāhiyyāt* (*Metaphysics* of the
*Shifāʾ*) I.6-7 and VIII.1, as reported by the Stanford Encyclopedia article
"Ibn Sina's metaphysics" (read in full where it treats these chapters), which
cites the Arabic by page and line. The Arabic itself and Marmura's translation
were not to be had; no quotation here is in Avicenna's words.

`Basic` reads "possible" as "has a cause". Avicenna's possible is first a
statement about an essence: it neither requires nor excludes existence. That
such a thing "does not exist in itself and therefore always receives existence
from something else" (*Ilāhiyyāt* I.7, as the article puts it) is then a claim,
and the other direction, that nothing necessary in itself has a cause, is a
second. -/

namespace Avicenna
variable {α : Type} (c : α → α → Prop)

section InItself
variable (selfNec : α → Prop)

/-- Existence does not follow from what it is. -/
def PossibleInItself (x : α) : Prop := ¬ selfNec x

/-- What is possible in itself receives existence from another. -/
def PossibleNeedsCause : Prop := ∀ x, PossibleInItself selfNec x → Possible c x

/-- What is necessary in itself has no cause: it is "independent", "rich". -/
def NecessaryUncaused : Prop := ∀ x, selfNec x → ¬ Possible c x

/-- With both, necessary in the sense of `Basic` is necessary in itself. -/
theorem uncaused_iff_necessary_in_itself (a : PossibleNeedsCause c selfNec)
    (b : NecessaryUncaused c selfNec) (x : α) : Necessary c x ↔ selfNec x :=
  ⟨fun n => Classical.byContradiction fun ns => n (a x ns), fun s => b x s⟩

/-- Without the first: a thing that might not have been and has no cause. -/
theorem needs_possible_caused :
    ∃ (c : Unit → Unit → Prop) (selfNec : Unit → Prop),
      PossibleInItself selfNec () ∧ ¬ Possible c () ∧ NecessaryUncaused c selfNec :=
  ⟨fun _ _ => False, fun _ => False, fun h => h, fun ⟨_, h⟩ => h, fun _ h => h.elim⟩

/-- Without the second: something necessary in itself that has a cause. -/
theorem needs_necessary_uncaused :
    ∃ (c : Bool → Bool → Prop) (selfNec : Bool → Prop),
      selfNec false ∧ Possible c false ∧ PossibleNeedsCause c selfNec :=
  ⟨fun y x => y = true ∧ x = false, fun _ => True, trivial, ⟨true, rfl, rfl⟩,
    fun _ h => absurd trivial h⟩

/-- So the division "necessary or possible" is excluded middle on `selfNec`, and
the argument's own division, by causes, is the same only given the two premises. -/
theorem division (x : α) : selfNec x ∨ PossibleInItself selfNec x :=
  Classical.em _

end InItself

/-! ### The cause of existence exists along with the effect

*Ilāhiyyāt* VI.2 and VIII.1: "the cause of the existence of a thing exists along
with it". Then the causes of what exists now all exist now. -/

section Along
variable (ex : α → Nat → Prop)

def Along : Prop := ∀ y x, c y x → ∀ t, ex x t → ex y t

/-- Coexistence alone does not stop an endless chain: all of it exists together. -/
theorem endless_chain_coexists :
    ∃ (c : Nat → Nat → Prop) (ex : Nat → Nat → Prop),
      Along c ex ∧ (∀ x, ex x 0) ∧ ∀ x, Possible c x :=
  ⟨fun y x => y = x + 1, fun _ _ => True, fun _ _ _ _ _ => trivial, fun _ => trivial,
    fun x => ⟨x + 1, rfl⟩⟩

/-- It is the premise that only finitely many things exist at once (no actual
infinity of causes) that, with coexistence and no circle, gives something
necessary. -/
theorem necessary_among_coexisting (along : Along c ex) (before : α → α → Prop)
    (irr : ∀ x, ¬ before x x) (tr : ∀ x y z, before x y → before y z → before x z)
    (sub : ∀ y x, c y x → before y x) (t : Nat) (l : List α)
    (finite : ∀ x, ex x t → x ∈ l) (a : α) (ha : ex a t) :
    ∃ x, ex x t ∧ Necessary c x := by
  classical
  have min : ∀ (l : List α) (a : α), ∃ m ∈ a :: l, ∀ y ∈ a :: l, ¬ before y m := by
    intro l
    induction l with
    | nil =>
      intro a
      exact ⟨a, by simp, fun y hy => by
        rcases List.mem_singleton.mp hy with rfl; exact irr _⟩
    | cons b l ih =>
      intro a
      obtain ⟨m, hm, h⟩ := ih b
      by_cases ham : before a m
      · refine ⟨a, List.mem_cons_self, fun y hy hya => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact irr _ hya
        · exact h y hy (tr _ _ _ hya ham)
      · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ham
        · exact h y hy
  obtain ⟨m, hm, h⟩ := min (l.filter (fun x => decide (ex x t))) a
  have hme : ex m t := by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ha
    · exact of_decide_eq_true (List.mem_filter.mp hm).2
  refine ⟨m, hme, fun ⟨y, hy⟩ => h y ?_ (sub y m hy)⟩
  exact List.mem_cons_of_mem a (List.mem_filter.mpr ⟨finite y (along y m hy t hme),
    decide_eq_true (along y m hy t hme)⟩)

end Along

end Avicenna
