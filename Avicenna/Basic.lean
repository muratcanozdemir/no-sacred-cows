/-! Avicenna's proof of the Necessary Existent: *al-Najāt* (tr. McGinnis and
Reisman), *al-Ishārāt* IV (tr. Inati), *al-Risāla al-ʿArshiyya* (tr. Hourani).

`c y x`: `y` gives `x` its existence. Everything quantified over exists. A thing
is possible in itself if it has a cause, and necessary in itself if it has none
(*ʿArshiyya*). -/

namespace Avicenna
variable {α : Type} (c : α → α → Prop)

def Possible (x : α) : Prop := ∃ y, c y x
def Necessary (x : α) : Prop := ¬ Possible c x

/-- "Undoubtedly there is existence, and all existence is either necessary or
possible." -/
theorem either (x : α) : Necessary c x ∨ Possible c x :=
  (Classical.em (Possible c x)).symm

/-- One thing gives existence to the whole of `S`: "a cause of the totality is
primarily a cause of the existence of its members". -/
def CausesAll (y : α) (S : α → Prop) : Prop := ∀ x, S x → c y x

/-- "The totality needs for existence something that provides existence", one
thing, whether the totality is "finite or infinite". -/
def TotalityHasOneCause : Prop := (∃ x, Possible c x) → ∃ y, CausesAll c y (Possible c)

/-- "It would be a cause of its own existence, which is impossible." -/
def NoSelfCause : Prop := ∀ x, ¬ c x x

/-- **The Najāt's proof.** Valid, with no premise about infinite regress. -/
theorem necessary_exists [Nonempty α] (t : TotalityHasOneCause c) (n : NoSelfCause c) :
    ∃ x, Necessary c x := by
  refine Classical.byContradiction fun none => ?_
  have all : ∀ x, Possible c x := fun x =>
    Classical.byContradiction fun h => none ⟨x, h⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨y, hy⟩ := t ⟨x, all x⟩
  exact n y (hy y (all y))

/-- The cause of the totality is outside it, hence necessary in itself. -/
theorem cause_is_outside (n : NoSelfCause c) (y : α) (h : CausesAll c y (Possible c)) :
    Necessary c y := fun p => n y (h y p)

/-! ### Each member explained, the whole not by one thing -/

/-- Every member of `S` has a cause in `S`: Hume's "the parts explain the
whole". -/
def CausedFromWithin (S : α → Prop) : Prop := ∀ x, S x → ∃ y, S y ∧ c y x

/-- An endless chain, `n+1` causing `n`: nothing causes itself, every member has
a cause among the members, and nothing is necessary. -/
theorem needs_one_cause :
    ∃ c : Nat → Nat → Prop, NoSelfCause c ∧ CausedFromWithin c (fun _ => True) ∧
      (∀ x, Possible c x) ∧ ¬ TotalityHasOneCause c := by
  refine ⟨fun y x => y = x + 1, fun x h => by simp at h, fun x _ => ⟨x + 1, trivial, rfl⟩,
    fun x => ⟨x + 1, rfl⟩, fun t => ?_⟩
  obtain ⟨y, hy⟩ := t ⟨0, 1, rfl⟩
  have := hy y ⟨y + 1, rfl⟩
  omega

/-- Two things that keep each other in being do the same with a finite whole. -/
theorem circle_refutes_one_cause :
    ∃ c : Bool → Bool → Prop, NoSelfCause c ∧ (∀ x, Possible c x) ∧
      CausedFromWithin c (fun _ => True) ∧ ¬ TotalityHasOneCause c := by
  refine ⟨fun y x => y ≠ x, fun _ h => h rfl, fun x => ⟨!x, by cases x <;> decide⟩,
    fun x _ => ⟨!x, trivial, by cases x <;> decide⟩, fun t => ?_⟩
  obtain ⟨y, hy⟩ := t ⟨true, false, by decide⟩
  exact hy y ⟨!y, by cases y <;> decide⟩ rfl

/-- "Any cause of the whole is a cause of the members" is what keeps a member
from being the cause of the whole. -/
theorem no_member_causes_whole (n : NoSelfCause c) (S : α → Prop) (y : α) (m : S y) :
    ¬ CausesAll c y S := fun h => n y (h y m)

/-! ### The ʿArshiyya: an endless series would realise nothing -/

/-- Brought into existence: by having no cause, or by a cause that already is. -/
inductive Realised : α → Prop
  | first {x} : Necessary c x → Realised x
  | from_ {x y} : c y x → Realised y → Realised x

/-- "Possibles terminate in something necessary of existence." -/
theorem possibles_terminate (x : α) (h : Realised c x) : ∃ y, Necessary c y := by
  induction h with
  | first n => exact ⟨_, n⟩
  | from_ _ _ ih => exact ih

/-- That whatever exists is realised in this sense is the premise: an endless
chain of causes realises nothing in it. -/
theorem needs_realisation (x : Nat) : ¬ Realised (fun y x : Nat => y = x + 1) x := by
  intro h
  induction h with
  | first n => exact n ⟨_, rfl⟩
  | from_ e _ ih => exact ih

/-- So without that premise: on such a chain every thing is caused, none by itself, and nothing
is necessary of existence. -/
theorem endless_without_necessary : ∃ c : Nat → Nat → Prop,
    (∀ x, Possible c x) ∧ NoSelfCause c ∧ ¬ ∃ y, Necessary c y :=
  ⟨fun y x => y = x + 1, fun _ => ⟨_, rfl⟩, fun x h => Nat.succ_ne_self x h.symm,
    fun ⟨_, n⟩ => n ⟨_, rfl⟩⟩

/-! ### "The possible in itself must become necessary through a cause" -/

section Modal
variable {W : Type} (ex : α → W → Prop)

/-- A cause necessitates: wherever it exists its effect does. -/
def Necessitates : Prop := ∀ y x, c y x → ∀ w, ex y w → ex x w

/-- Then whatever descends from something in every world, at any remove, is in
every world: none of it could have failed to be. Avicenna calls this necessity
through another. -/
theorem effects_in_every_world (n : Necessitates c ex) (a x : α)
    (everywhere : ∀ w, ex a w) (h : Relation.TransGen c a x) : ∀ w, ex x w := by
  induction h with
  | single e => exact fun w => n _ _ e w (everywhere w)
  | tail _ e ih => exact fun w => n _ _ e w (ih w)

/-- Without necessitation a necessary cause can have an effect that might not
have been. -/
theorem contingency_needs_unnecessitating :
    ∃ (c : Bool → Bool → Prop) (ex : Bool → Bool → Prop),
      c true false ∧ (∀ w, ex true w) ∧ ¬ ∀ w, ex false w :=
  ⟨fun y x => y = true ∧ x = false, fun x w => x = true ∨ w = true, ⟨rfl, rfl⟩,
    fun _ => .inl rfl, fun h => by have := h false; simp at this⟩

end Modal

/-! ### That there is only one (Ishārāt IV.18) -/

/-- What makes a necessary thing the one it is is its necessity: two necessary
things are not two. -/
def NecessityIndividuates : Prop := ∀ x y, Necessary c x → Necessary c y → x = y

theorem one_necessary_of_individuation (i : NecessityIndividuates c) (x y : α)
    (hx : Necessary c x) (hy : Necessary c y) : x = y := i x y hx hy

/-- Having no cause does not by itself make two things one. -/
theorem uniqueness_needs_individuation :
    ∃ c : Bool → Bool → Prop, NoSelfCause c ∧ Necessary c true ∧ Necessary c false ∧
      ¬ NecessityIndividuates c :=
  ⟨fun _ _ => False, fun _ h => h, fun ⟨_, h⟩ => h, fun ⟨_, h⟩ => h,
    fun i => Bool.noConfusion (i true false (fun ⟨_, h⟩ => h) (fun ⟨_, h⟩ => h))⟩

/-! ### When the totality premise is not needed, and when it is -/

/-- With finitely many things and no circle of causes, something is necessary
without any premise about the totality. `before` is causation taken along
chains: transitive, and never from a thing to itself. So the premise earns its
keep only for endless or circular causes. -/
theorem finite_needs_no_totality (before : α → α → Prop)
    (irr : ∀ x, ¬ before x x) (tr : ∀ x y z, before x y → before y z → before x z)
    (sub : ∀ y x, c y x → before y x) (a : α) (l : List α) (all : ∀ x, x ∈ a :: l) :
    ∃ x, Necessary c x := by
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
  obtain ⟨m, _, h⟩ := min l a
  exact ⟨m, fun ⟨y, hy⟩ => h y (all y) (sub y m hy)⟩

/-- Several things together may be the cause of the totality, each member caused
by one of them (Morvarid's many-to-one causation). -/
def CausedBy (Z S : α → Prop) : Prop := ∀ x, S x → ∃ y, Z y ∧ c y x

/-- Then the endless chain has its cause inside: all of it together. -/
theorem plural_cause_needs_no_outside :
    ∃ c : Nat → Nat → Prop, NoSelfCause c ∧ CausedBy c (fun _ => True) (fun _ => True) ∧
      ∀ x, Possible c x :=
  ⟨fun y x => y = x + 1, fun x h => by simp at h, fun x _ => ⟨x + 1, trivial, rfl⟩,
    fun x => ⟨x + 1, rfl⟩⟩

end Avicenna
