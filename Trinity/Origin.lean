/-! Why the Spirit is from the Son, and what blocks it.

Latin side: Aquinas, *Summa* I q.28 a.3 and q.36 a.2 (English, Dominican Fathers);
the Council of Florence, *Cantate Domino* (English, translator not named); the
Athanasian Creed (Latin: "Spiritus Sanctus a Patre et Filio"); Westminster
Confession II.3; Belgic Confession 8.
Greek side: the Creed of Constantinople 381 (Greek, Dossetti's edition: "ἐκ τοῦ
πατρὸς ἐκπορευόμενον"); Gregory of Nazianzus, Orations 31.8–9 and 39.12 (English,
NPNF); Photios, *Mystagogy* §§32–64 (English, translator not named); the Tomus of
1285, items 3–8 (Papadakis's English); the Confession of Dositheus, decree 1.

Three persons and a relation of origin. `org x y` reads "x is from y". -/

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

/-- Nothing is from itself. -/
def Irreflexive (t : Tri P) : Prop := ∀ x, ¬ t.org x x

/-- The Latin premise (I.28.3, I.36.2): distinct persons are distinguished only by
opposed relations, and the only opposed relations in God are those of origin, so
two distinct persons are related by origin one way or the other. -/
def OnlyOpposition (t : Tri P) : Prop :=
  ∀ x y, Person t x → Person t y → x ≠ y → t.org x y ∨ t.org y x

/-- What the Latin side concludes. -/
def Filioque (t : Tri P) : Prop := t.org t.h t.s

/-- Photios §45 and §63, Tomus 7: a person has one cause. Counted by persons. -/
def UniqueCause (t : Tri P) : Prop := ∀ x y z, t.org x y → t.org x z → y = z

/-- Florence: "the Father and the Son are not two principles of the holy Spirit,
but one principle". Causes are counted by principle, and `same` says when two
persons are one principle. -/
def UniquePrinciple (t : Tri P) (same : P → P → Prop) : Prop :=
  ∀ x y z, t.org x y → t.org x z → same y z

/-- Tomus 8: the Father is the Spirit's cause by virtue of the nature, so whoever
has the nature is a cause of whatever the Father causes. All three have it. -/
def GroundedInNature (t : Tri P) : Prop :=
  ∀ x y, Person t x → t.org y t.f → t.org y x

/-- Gregory of Nazianzus, Or. 31.9: the persons are told apart by being
unbegotten, begotten and proceeding, so by a mark each. -/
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

/-- Without the denial that the Son is from the Spirit, only the disjunction. -/
theorem either_way (t : Tri P) (d : Distinct t) (o : OnlyOpposition t) :
    t.org t.s t.h ∨ Filioque t :=
  o t.s t.h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) d.2.2

/-- And the disjunction does not settle the direction: with the Son from the Spirit
instead, the three are distinct, every two are related by origin, the Son and the Spirit
are each from the Father, and the Spirit is not from the Son. -/
theorem either_way_needs_denial : ∃ t : Tri (Fin 3),
    Distinct t ∧ FatherFirst t ∧ FromFather t ∧ Irreflexive t ∧ OnlyOpposition t ∧
      t.org t.s t.h ∧ ¬ Filioque t := by
  refine ⟨⟨0, 1, 2, fun x y => (y = 0 ∧ x ≠ 0) ∨ (x = 1 ∧ y = 2)⟩,
    ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; simp
  · simp [FromFather]
  · intro x h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact b a
    · exact absurd (a.symm.trans b) (by decide)
  · intro x y hx hy hne
    simp only [Person] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
  · simp
  · simp [Filioque]

/-- The derivation uses neither what is said of the Father nor irreflexivity. -/
theorem filioque_without_father_premises (t : Tri P) :
    Distinct t → OnlyOpposition t → SonNotFromSpirit t → Filioque t :=
  fun d o n => filioque_follows t d o n

/-! ### The Greek objection -/

/-- With one cause per person and the Spirit from the Father, the Spirit is not
from the Son. -/
theorem unique_cause_denies_filioque (t : Tri P) (d : Distinct t) (fa : FromFather t)
    (u : UniqueCause t) : ¬ Filioque t :=
  fun h => d.1 (u _ _ _ fa.2 h)

/-- The disagreement as one theorem: the Latin premises and the Greek one cannot
all hold. Here what is said of the Father is not idle. -/
theorem latin_greek_exclusive (t : Tri P) (d : Distinct t) (fa : FromFather t)
    (o : OnlyOpposition t) (n : SonNotFromSpirit t) (u : UniqueCause t) : False :=
  unique_cause_denies_filioque t d fa u (filioque_follows t d o n)

/-- Counting by principle with "same principle" as sameness is counting by person. -/
theorem unique_principle_eq (t : Tri P) :
    UniquePrinciple t (· = ·) ↔ UniqueCause t := Iff.rfl

/-- One cause per person gives one principle per person, for any sameness that is
reflexive. The converse fails: see `latin_not_unique_cause`. -/
theorem unique_cause_gives_principle (t : Tri P) (same : P → P → Prop)
    (u : UniqueCause t) (refl : ∀ x, same x x) : UniquePrinciple t same :=
  fun x y z a b => (u x y z a b) ▸ refl y

/-- Tomus 8: if causation passes by the nature, the Spirit causes itself. Nothing
is from itself, so the Father does not cause the Spirit by the nature. -/
theorem nature_ground_absurd (t : Tri P) (i : Irreflexive t) (fa : FromFather t) :
    ¬ GroundedInNature t :=
  fun g => i t.h (g t.h t.h (Or.inr (Or.inr rfl)) fa.2)

/-! ### Models -/

/-- The Greek reading: the Son and the Spirit are from the Father alone. -/
def greek : Tri (Fin 3) := ⟨0, 1, 2, fun x y => y = 0 ∧ x ≠ 0⟩

/-- The Latin reading: as the Greek, and the Spirit also from the Son. -/
def latin : Tri (Fin 3) := ⟨0, 1, 2, fun x y => (y = 0 ∧ x ≠ 0) ∨ (x = 2 ∧ y = 1)⟩

theorem greek_distinct : Distinct greek := ⟨by decide, by decide, by decide⟩
theorem latin_distinct : Distinct latin := ⟨by decide, by decide, by decide⟩

theorem greek_unique_cause : UniqueCause greek := by
  intro x y z a b; simp [greek] at a b; simp [a.1, b.1]

theorem greek_father : FatherFirst greek ∧ FromFather greek ∧ SonNotFromSpirit greek ∧
    Irreflexive greek := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [FatherFirst, FromFather, SonNotFromSpirit, Irreflexive, greek]

/-- The Greek model fails the Latin premise: the Son and the Spirit are not
related by origin, yet they differ. -/
theorem greek_not_opposed : ¬ OnlyOpposition greek := by
  intro o
  have := o 1 2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide)
  simp [greek] at this

/-- Telling the persons apart by a mark each does not need opposition. -/
def greekModes : Modes greek := ⟨fun x => x.val, fun _ => ⟨by decide, by decide, by decide⟩⟩

/-- The Greek premises (three, first, from the Father, Son not from Spirit, one
cause each, irreflexive) are consistent, with a mark for each person, and the
Spirit is not from the Son. -/
theorem greek_consistent :
    Distinct greek ∧ FatherFirst greek ∧ FromFather greek ∧ SonNotFromSpirit greek ∧
      Irreflexive greek ∧ UniqueCause greek ∧ ¬ Filioque greek ∧ ¬ OnlyOpposition greek ∧
      Nonempty (Modes greek) :=
  ⟨greek_distinct, greek_father.1, greek_father.2.1, greek_father.2.2.1, greek_father.2.2.2,
    greek_unique_cause, unique_cause_denies_filioque greek greek_distinct greek_father.2.1
      greek_unique_cause, greek_not_opposed, ⟨greekModes⟩⟩

/-- In the Latin model the Father and the Son are one principle of the Spirit. -/
def latinSame : Fin 3 → Fin 3 → Prop := fun x y => x = y ∨ (x.val < 2 ∧ y.val < 2)

/-- The Latin premises are consistent: the opposition premise, the Spirit from the
Father and the Son, one principle by Florence's counting. -/
theorem latin_consistent :
    Distinct latin ∧ FatherFirst latin ∧ FromFather latin ∧ SonNotFromSpirit latin ∧
      Irreflexive latin ∧ OnlyOpposition latin ∧ Filioque latin ∧
      UniquePrinciple latin latinSame := by
  refine ⟨latin_distinct, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; simp [latin]
  · simp [FromFather, latin]
  · simp [SonNotFromSpirit, latin]
  · intro x h
    simp only [latin] at h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact b a
    · exact absurd (a.symm.trans b) (by decide)
  · intro x y hx hy hne
    simp only [Person, latin] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [latin]
  · simp [Filioque, latin]
  · intro x y z a b
    simp only [latin] at a b
    simp only [latinSame]
    omega

/-- The Latin model has two persons as sources of the Spirit, so counted by person
it fails one cause each. The Latin side has to hold, with Florence, that two
persons can be one principle, and the Greek side, with the Tomus, that they
cannot: the question is the unit of counting, and that is a premise. -/
theorem latin_not_unique_cause : ¬ UniqueCause latin := by
  intro u
  have := u 2 0 1 (by simp [latin]) (by simp [latin])
  exact absurd this (by decide)

/-- Everything but the opposition and unique-cause premises is satisfied by both. -/
theorem shared_premises_open :
    (Distinct latin ∧ FatherFirst latin ∧ FromFather latin ∧ SonNotFromSpirit latin ∧
      Irreflexive latin ∧ Filioque latin) ∧
    (Distinct greek ∧ FatherFirst greek ∧ FromFather greek ∧ SonNotFromSpirit greek ∧
      Irreflexive greek ∧ ¬ Filioque greek) :=
  ⟨⟨latin_consistent.1, latin_consistent.2.1, latin_consistent.2.2.1, latin_consistent.2.2.2.1,
    latin_consistent.2.2.2.2.1, latin_consistent.2.2.2.2.2.2.1⟩,
   ⟨greek_consistent.1, greek_consistent.2.1, greek_consistent.2.2.1, greek_consistent.2.2.2.1,
    greek_consistent.2.2.2.2.1, greek_consistent.2.2.2.2.2.2.1⟩⟩

end Trinity.Origin
