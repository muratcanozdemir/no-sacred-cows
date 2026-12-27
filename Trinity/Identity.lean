import Justification.Basic
/-! The logical problem: each person is God, there is one God, and the persons are
distinct. Athanasian Creed (Latin: "non tres dii, sed unus est Deus", "alia est
enim persona Patris alia Filii alia Spiritus Sancti"); Lateran IV, chapter 2
(Tanner's English); Aquinas I.28.3 ad 1 and I.39.1 (Dominican Fathers); Belgic
Confession 8; Augsburg I. Relative identity is a later proposal; no text of it
was read, and the lemma below is only the logic of it.

A reading is how "x is y" is taken in "each of the three persons is that reality",
on four things: the Father, the Son, the Spirit (0, 1, 2) and the one reality (3). -/

namespace Trinity.Identity

structure Reading where
  /-- "x is y", in the creeds' sense. -/
  is : Fin 4 → Fin 4 → Prop
  /-- "x is a part of y". -/
  part : Fin 4 → Fin 4 → Prop

/-- One of the three persons. -/
abbrev Pers (x : Fin 4) : Prop := x.val < 3

/-- Lateran IV, ch. 2: "each of the three persons is that reality", the Lombard's
*res*, "substance, essence or divine nature". -/
def Lombard (m : Reading) : Prop := ∀ p, Pers p → m.is p 3

/-- The words of the creeds are about identity: whatever is, is the same as what
it is. This is the premise on which the problem arises. -/
def IsIdentity (m : Reading) : Prop := ∀ x y, m.is x y → x = y

/-- The social reading of the unity: each person is a part of the one reality. -/
def Collective (m : Reading) : Prop := ∀ p, Pers p → m.part p 3

/-- What Lateran IV condemns in Joachim: that there is no reality which is the
Father and the Son and the Spirit. -/
def NoCommonReality (m : Reading) : Prop := ¬ ∃ r, m.is 0 r ∧ m.is 1 r ∧ m.is 2 r

/-! ### The problem -/

/-- With "is" as identity, the Lombard's sentence makes the persons one. -/
theorem lombard_identity_inconsistent (m : Reading) (l : Lombard m) (i : IsIdentity m) : False := by
  have h0 := i _ _ (l 0 (by decide))
  have h1 := i _ _ (l 1 (by decide))
  exact absurd (h0.trans h1.symm) (by decide)

/-- What the problem needs of "is": if the persons are each the reality and no one
is another, "is" cannot be symmetric and transitive together. So the creedal
"is" is not an equivalence relation, and each way out gives up one of the
properties, or the distinctness. -/
theorem creedal_is_not_equivalence (m : Reading) (l : Lombard m)
    (apart : ∀ p q, Pers p → Pers q → p ≠ q → ¬ m.is p q) :
    ¬ ((∀ x y, m.is x y → m.is y x) ∧ (∀ x y z, m.is x y → m.is y z → m.is x z)) := by
  rintro ⟨sy, tr⟩
  exact apart 0 1 (by decide) (by decide) (by decide) (tr _ _ _ (l 0 (by decide)) (sy _ _ (l 1 (by decide))))

/-- The logic of relative identity: if the Father is the same divinity as the Son
and not the same person, and the Father is the same person as himself, then
"the same divinity" does not obey Leibniz's law. Relative identity gives up
that law for the relation that holds between persons. -/
theorem same_divinity_not_leibnizian {α : Type} (sameD sameP : α → α → Prop)
    (refl : ∀ x, sameP x x) (a b : α) (h : sameD a b) (hn : ¬ sameP a b) :
    ¬ ∀ x y, sameD x y → ∀ Q : α → Prop, Q x → Q y :=
  fun L => hn (L a b h (fun z => sameP a z) (refl a))

/-- The relative reading is consistent: three things, all the same divinity, none
the same person as another. -/
theorem relative_consistent :
    ∃ (sameD sameP : Fin 3 → Fin 3 → Prop),
      (∀ x y, sameD x y) ∧ (∀ x y, sameP x y ↔ x = y) := ⟨fun _ _ => True, (· = ·), fun _ _ => trivial, fun _ _ => Iff.rfl⟩

/-! ### Lateran IV against Joachim -/

/-- The Lombard's reading: each person is the reality (in a sense that is not
identity), and the persons are no parts. -/
def lombardModel : Reading := ⟨fun x y => y = 3 ∨ x = y, fun _ _ => False⟩

/-- The collective reading with "is" as identity. -/
def collectiveIdentity : Reading := ⟨fun x y => x = y, fun p q => Pers p ∧ q = 3⟩

/-- The collective reading with "is" as sharing the nature. -/
def collectiveNature : Reading := ⟨fun x y => y = 3 ∨ x = y, fun p q => Pers p ∧ q = 3⟩

/-- The Lombard's doctrine, as the council states it. -/
def LombardDoctrine (m : Reading) : Prop := Lombard m

/-- The collective doctrine with identity: the persons are parts, and "is" is
identity. This is the version the council condemns in Joachim. -/
def CollectiveDoctrine (m : Reading) : Prop := Collective m ∧ IsIdentity m

/-- The Lombard's doctrine is clear of the condemned sentence: it entails that
there is a reality which each person is. -/
theorem lombard_clear : Justification.ClearOf LombardDoctrine NoCommonReality :=
  ⟨⟨lombardModel, fun _ _ => Or.inl rfl⟩,
   fun _ l hc => hc ⟨3, l 0 (by decide), l 1 (by decide), l 2 (by decide)⟩⟩

/-- The collective doctrine with identity falls under it: if "is" is identity,
no thing is each of three distinct persons. -/
theorem collective_identity_falls_under :
    Justification.FallsUnder CollectiveDoctrine NoCommonReality :=
  ⟨⟨collectiveIdentity, fun p hp => ⟨hp, rfl⟩, fun _ _ h => h⟩,
   fun _ ⟨_, i⟩ ⟨r, h0, h1, _⟩ => absurd ((i _ _ h0).trans (i _ _ h1).symm) (by decide)⟩

/-- The social reading alone leaves the condemned sentence open: it holds when
"is" is identity and fails when "is" is sharing the nature. Whether the council's
condemnation reaches the social Trinitarian turns on that one premise. -/
theorem collective_alone_open : Justification.LeavesOpen Collective NoCommonReality :=
  ⟨⟨collectiveIdentity, fun p hp => ⟨hp, rfl⟩,
    fun ⟨r, h0, h1, _⟩ => absurd (h0.trans h1.symm) (by decide)⟩,
   ⟨collectiveNature, fun p hp => ⟨hp, rfl⟩,
    fun h => h ⟨3, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩⟩⟩

/-! ### The Athanasian counting -/

/-- "Et tamen non tres aeterni, sed unus aeternus": one P, when any two things with
P are the same by `same`. -/
def NumberOne {α : Type} (same : α → α → Prop) (P : α → Prop) : Prop :=
  ∀ x y, P x → P y → same x y

/-- Counted by person, three divine persons are three gods. -/
theorem counted_by_person_is_three : ¬ NumberOne (α := Fin 3) (· = ·) (fun _ => True) :=
  fun h => absurd (h 0 1 trivial trivial) (by decide)

/-- Counted by the one nature, they are one God, and the persons stay three. So the
creed's "et tamen" needs a counting that is not identity of persons. Which one it
uses is a premise. -/
theorem counted_by_nature_is_one :
    NumberOne (α := Fin 3) (fun _ _ => True) (fun _ => True) ∧
      (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 :=
  ⟨fun _ _ _ _ => trivial, by decide, by decide, by decide⟩

end Trinity.Identity
