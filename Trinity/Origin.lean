/-! Why the Spirit is from the Son, and what blocks it: Aquinas, *Summa* I q.36
a.2 and q.28 a.3 (English, Dominican Fathers); *Cantate Domino* (Florence); the
1995 Vatican document for the Greek position, second hand.

Three persons and a relation of origin. `org x y` reads "x is from y". The
argument is Aquinas's: persons are told apart only by opposed relations, and the
only opposed relations in God are those of origin. -/

namespace Trinity.Origin

/-- The Father, the Son and the Spirit, and who is from whom. -/
structure Tri (P : Type) where
  f : P
  s : P
  h : P
  org : P → P → Prop

variable {P : Type}

/-- One of the three. -/
def Person (t : Tri P) (x : P) : Prop := x = t.f ∨ x = t.s ∨ x = t.h

/-- The three are three: no two are the same. -/
def Distinct (t : Tri P) : Prop := t.f ≠ t.s ∧ t.f ≠ t.h ∧ t.s ≠ t.h

/-- "Principle without principle" (Florence): the Father is from no one. -/
def FatherFirst (t : Tri P) : Prop := ∀ y, ¬ t.org t.f y

/-- The Son and the Spirit are each from the Father. -/
def FromFather (t : Tri P) : Prop := t.org t.s t.f ∧ t.org t.h t.f

/-- "Either the Son is from the Holy Ghost; which no one says" (I.36.2). -/
def SonNotFromSpirit (t : Tri P) : Prop := ¬ t.org t.s t.h

/-- The Latin premise (I.28.3, I.36.2): distinct persons are distinguished only by
opposed relations, and the only opposed relations in God are those of origin, so
two distinct persons are related by origin one way or the other. -/
def OnlyOpposition (t : Tri P) : Prop :=
  ∀ x y, Person t x → Person t y → x ≠ y → t.org x y ∨ t.org y x

/-- What the Latin side concludes. -/
def Filioque (t : Tri P) : Prop := t.org t.h t.s

/-- The strong reading of the monarchy of the Father: whatever is from anyone is
from the Father, immediately. -/
def StrongMonarchy (t : Tri P) : Prop := ∀ x y, t.org x y → y = t.f

/-- The weak reading: every other person is from the Father, directly or through
another person. -/
def WeakMonarchy (t : Tri P) : Prop :=
  ∀ x, Person t x → x ≠ t.f → t.org x t.f ∨ ∃ y, Person t y ∧ t.org x y ∧ t.org y t.f

/-- The Greek premise as the 1995 document reports it: the persons are told apart
by how each has its origin, not only by relations of opposition. -/
structure Modes (t : Tri P) where
  mode : P → Nat
  apart : Distinct t → mode t.f ≠ mode t.s ∧ mode t.f ≠ mode t.h ∧ mode t.s ≠ mode t.h

/-! ### The Latin argument -/

/-- I.36.2: with the three distinct, opposition required, and the Son not from the
Spirit, the Spirit is from the Son. -/
theorem filioque_follows (t : Tri P) (d : Distinct t) (o : OnlyOpposition t)
    (n : SonNotFromSpirit t) : Filioque t := by
  rcases o t.s t.h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) d.2.2 with h | h
  · exact absurd h n
  · exact h

/-- The Latin argument never uses what is said of the Father: `FatherFirst` and
`FromFather` are idle. They are what Aquinas uses to show that the Father's two
relations do not distinguish Son from Spirit, which is a different point. -/
theorem filioque_without_father_premises (t : Tri P) :
    Distinct t → OnlyOpposition t → SonNotFromSpirit t → Filioque t :=
  fun d o n => filioque_follows t d o n

/-- Without the denial that the Son is from the Spirit, only the disjunction. -/
theorem either_way (t : Tri P) (d : Distinct t) (o : OnlyOpposition t) :
    t.org t.s t.h ∨ Filioque t :=
  o t.s t.h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) d.2.2

/-! ### What blocks it -/

/-- The strong monarchy and the Latin premise cannot both hold of three distinct
persons. This is the whole disagreement as a theorem. -/
theorem monarchy_excludes_opposition (t : Tri P) (d : Distinct t)
    (m : StrongMonarchy t) (o : OnlyOpposition t) : False := by
  rcases o t.s t.h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) d.2.2 with h | h
  · exact d.2.1 (m _ _ h).symm
  · exact d.1 (m _ _ h).symm

/-- With the strong monarchy the Spirit is not from the Son. -/
theorem strong_monarchy_denies_filioque (t : Tri P) (d : Distinct t)
    (m : StrongMonarchy t) : ¬ Filioque t :=
  fun h => d.1 (m _ _ h).symm

/-! ### Models -/

/-- The Greek reading: the Son and the Spirit are from the Father alone. -/
def greek : Tri (Fin 3) := ⟨0, 1, 2, fun x y => y = 0 ∧ x ≠ 0⟩

/-- The Latin reading: as the Greek, and the Spirit also from the Son. -/
def latin : Tri (Fin 3) := ⟨0, 1, 2, fun x y => (y = 0 ∧ x ≠ 0) ∨ (x = 2 ∧ y = 1)⟩

/-- The three are distinct in both. -/
theorem greek_distinct : Distinct greek := ⟨by decide, by decide, by decide⟩
theorem latin_distinct : Distinct latin := ⟨by decide, by decide, by decide⟩

/-- The Greek model satisfies the strong monarchy and the Father premises. -/
theorem greek_monarchy : StrongMonarchy greek := by
  intro x y h; simp [greek] at h; simp [greek, h.1]
theorem greek_father : FatherFirst greek ∧ FromFather greek ∧ SonNotFromSpirit greek := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [FatherFirst, FromFather, SonNotFromSpirit, greek]

/-- The Greek model fails the Latin premise: the Son and the Spirit are not
related by origin, yet they differ. -/
theorem greek_not_opposed : ¬ OnlyOpposition greek := by
  intro o
  have := o 1 2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide)
  simp [greek] at this

/-- Telling the persons apart by mode does not need opposition: the Greek model
has three distinct modes. -/
def greekModes : Modes greek := ⟨fun x => x.val, fun _ => ⟨by decide, by decide, by decide⟩⟩

/-- The Greek premises (three, first, from the Father, Son not from Spirit,
strong monarchy, modes) are consistent, and the Spirit is not from the Son. -/
theorem greek_consistent :
    Distinct greek ∧ FatherFirst greek ∧ FromFather greek ∧ SonNotFromSpirit greek ∧
      StrongMonarchy greek ∧ ¬ Filioque greek :=
  ⟨greek_distinct, greek_father.1, greek_father.2.1, greek_father.2.2, greek_monarchy,
    strong_monarchy_denies_filioque greek greek_distinct greek_monarchy⟩

/-- The Latin premises are consistent, and give the Spirit from the Son. -/
theorem latin_consistent :
    Distinct latin ∧ FatherFirst latin ∧ FromFather latin ∧ SonNotFromSpirit latin ∧
      OnlyOpposition latin ∧ Filioque latin := by
  refine ⟨latin_distinct, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; simp [latin]
  · simp [FromFather, latin]
  · simp [SonNotFromSpirit, latin]
  · intro x y hx hy hne
    simp only [Person, latin] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [latin]
  · simp [Filioque, latin]

/-- The weak monarchy sits with the Latin model: the Father is the ultimate source
of both, the Spirit being from the Son who is from the Father. So the 1995
document's demand that the filioque not contradict the monarchy is met by this
reading of the monarchy and not by the strong one. -/
theorem latin_weak_monarchy : WeakMonarchy latin := by
  intro x hx hne
  simp only [Person, latin] at hx
  rcases hx with rfl | rfl | rfl
  · exact absurd rfl hne
  · left; simp [latin]
  · left; simp [latin]

/-- The strong monarchy fails in the Latin model. -/
theorem latin_not_strong : ¬ StrongMonarchy latin := by
  intro m
  have := m 2 1 (by simp [latin])
  exact absurd this (by decide)

/-- The Greek premises leave the filioque open only if the strong monarchy is
dropped: without it the Greek bundle is satisfied by the Latin model too. -/
theorem without_monarchy_open :
    (Distinct latin ∧ FatherFirst latin ∧ FromFather latin ∧ SonNotFromSpirit latin ∧ Filioque latin) ∧
    (Distinct greek ∧ FatherFirst greek ∧ FromFather greek ∧ SonNotFromSpirit greek ∧ ¬ Filioque greek) :=
  ⟨⟨latin_consistent.1, latin_consistent.2.1, latin_consistent.2.2.1, latin_consistent.2.2.2.1,
    latin_consistent.2.2.2.2.2⟩,
   ⟨greek_consistent.1, greek_consistent.2.1, greek_consistent.2.2.1, greek_consistent.2.2.2.1,
    greek_consistent.2.2.2.2.2⟩⟩

end Trinity.Origin
