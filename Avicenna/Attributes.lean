import Avicenna.Basic

/-! # From the necessary existent to its attributes

Passages as quoted and translated in Peter Adamson, "From the necessary existent to
God" (in *Interpreting Avicenna*, ch. 9; read in full), from the *Ishārāt* (tr. Inati
and Mayer), the *Najāt* (tr. McGinnis and Reisman) and the *Metaphysics of the
Healing* (tr. Marmura); and the argument for an independent being reconstructed in
Morvarid, "Varieties of Avicennian arguments" (*Religious Studies* 58, 2022; the
reconstruction read in full). The *Metaphysics of the Healing* itself was not
obtained in an authorised copy.

Ishārāt IV.21: "If the essence of the necessary existent were composed of two or
more things that came together, it would be necessary through them. Then one of them,
or all of them, would be prior to the necessary existent, and would give rise to it."

Ishārāt IV.28: "The First is intelligible of essence ... And you know that what is
like this intellects itself and is intellected by itself." -/

namespace Avicenna

/-! ### The argument for an independent being (Morvarid's argument A) -/

section ArgumentA
variable {α : Type} (Part : α → α → Prop) (Cause : α → α → Prop)

/-- Whatever causes a whole causes each of its parts: the transfer principle. -/
def Transfer : Prop := ∀ y t, Cause y t → ∀ x, Part x t → Cause y x

/-- There is a whole of which everything is part. -/
def Totality : Prop := ∃ t, ∀ x, Part x t

/-- If everything has a cause, the cause of the totality is part of it, and by transfer
causes itself. -/
theorem some_thing_uncaused (_refl : ∀ x, Part x x) (tot : Totality Part)
    (tr : Transfer Part Cause) (irr : ∀ x, ¬ Cause x x) :
    ¬ ∀ x, ∃ y, Cause y x := by
  obtain ⟨t, ht⟩ := tot
  intro all
  obtain ⟨y, hy⟩ := all t
  exact irr y (tr y t hy y (ht y))

/-- Parts that cause the whole they make refute transfer: the whole is caused by its
parts, and each part is caused by the next, and every one has a cause. -/
theorem argument_a_needs_transfer :
    ∃ (Part Cause : Option Nat → Option Nat → Prop),
      (∀ x, Part x x) ∧ Totality Part ∧ (∀ x, ¬ Cause x x) ∧ (∀ x, ∃ y, Cause y x) ∧
      ¬ Transfer Part Cause := by
  refine ⟨fun x t => x = t ∨ t = none,
    fun y x => (∃ n, y = some (n + 1) ∧ x = some n) ∨ (∃ n, y = some n ∧ x = none),
    fun x => Or.inl rfl, ⟨none, fun x => Or.inr rfl⟩, ?_, ?_, ?_⟩
  · rintro x (⟨n, h1, h2⟩ | ⟨n, h1, h2⟩) <;> subst h1 <;> simp_all
  · intro x
    cases x with
    | none => exact ⟨some 0, Or.inr ⟨0, rfl, rfl⟩⟩
    | some n => exact ⟨some (n + 1), Or.inl ⟨n, rfl, rfl⟩⟩
  · intro tr
    have := tr (some 0) none (Or.inr ⟨0, rfl, rfl⟩) (some 1) (Or.inr rfl)
    rcases this with ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩
    · simp at h1 h2 <;> omega
    · simp at h1 h2

end ArgumentA

/-! ### Simplicity: Ishārāt IV.21 -/

section Simplicity
variable {α : Type} (c : α → α → Prop) (ProperPart : α → α → Prop)

/-- A whole is necessary through its parts: they come before it and give rise to it. -/
def WholeFromParts : Prop := ∀ p x, ProperPart p x → c p x

theorem necessary_is_simple (w : WholeFromParts c ProperPart) (x : α) (n : Necessary c x) :
    ¬ ∃ p, ProperPart p x :=
  fun ⟨p, hp⟩ => n ⟨p, w p x hp⟩

/-- If the whole comes first and the parts are from it, an uncaused whole may have
parts. -/
theorem simplicity_needs_parts_first :
    ∃ (c ProperPart : Bool → Bool → Prop), Necessary c true ∧ ProperPart false true ∧
      ¬ WholeFromParts c ProperPart :=
  ⟨fun y x => y = true ∧ x = false, fun p x => p = false ∧ x = true,
    fun ⟨_, h⟩ => by simp at h, ⟨rfl, rfl⟩,
    fun w => by simpa using w false true ⟨rfl, rfl⟩⟩

end Simplicity

/-! ### No quiddity beyond existence: Cure VIII.4 -/

section Quiddity
variable {α : Type} (c : α → α → Prop) (Quid : α → Prop)

/-- "Everything that has a quiddity which is not being (anniyya) is caused." -/
def QuiddityIsCaused : Prop := ∀ x, Quid x → Possible c x

theorem necessary_has_no_quiddity (q : QuiddityIsCaused c Quid) (x : α)
    (n : Necessary c x) : ¬ Quid x :=
  fun h => n (q x h)

/-- A form or a number that has a nature and no cause is what the premise excludes by
fiat. -/
theorem quiddity_needs_cause :
    ∃ (c : Unit → Unit → Prop) (Quid : Unit → Prop), Necessary c () ∧ Quid () ∧
      ¬ QuiddityIsCaused c Quid :=
  ⟨fun _ _ => False, fun _ => True, fun ⟨_, h⟩ => h, trivial, fun q => by
    obtain ⟨_, h⟩ := q () trivial; exact h⟩

end Quiddity

/-! ### Intellect: Ishārāt III.22 and IV.28 -/

section Intellect
variable {α : Type} (Immaterial Intelligible SelfSubsistent Intellect : α → Prop)

/-- "Whatever is such as to become an intelligible form and is self-subsistent is
also such as to intellect." -/
def SubsistingIntelligibleThinks : Prop :=
  ∀ x, Intelligible x → SelfSubsistent x → Intellect x

theorem first_is_intellect (m : ∀ x, Immaterial x → Intelligible x)
    (t : SubsistingIntelligibleThinks Intelligible SelfSubsistent Intellect) (x : α)
    (i : Immaterial x) (s : SelfSubsistent x) : Intellect x :=
  t x (m x i) s

/-- A form that subsists by itself and is intelligible and does not think. -/
theorem intellect_needs_subsisting_intelligible_to_think :
    ∃ (Intelligible SelfSubsistent Intellect : Unit → Prop),
      Intelligible () ∧ SelfSubsistent () ∧ ¬ Intellect () ∧
      ¬ SubsistingIntelligibleThinks Intelligible SelfSubsistent Intellect :=
  ⟨fun _ => True, fun _ => True, fun _ => False, trivial, trivial, fun h => h,
    fun t => t () trivial trivial⟩

end Intellect

/-! ### Pure good: Najāt, "whatever necessarily exists through itself is pure good" -/

section Good
variable {α W : Type} (ex : α → W → Prop)

/-- Evil is absence: it suffers absence if there is a world where it is not. -/
def SuffersAbsence (x : α) : Prop := ∃ w, ¬ ex x w

/-- Read as absence anywhere, nothing but what exists in every world is pure good. -/
theorem pure_good_is_necessary (x : α) : ¬ SuffersAbsence ex x ↔ ∀ w, ex x w :=
  ⟨fun h w => Classical.byContradiction fun n => h ⟨w, n⟩,
   fun h ⟨w, n⟩ => n (h w)⟩

/-- Read as absence at some time of the actual world, a thing possible in itself but
everlastingly caused (Avicenna's celestial intellects) is as good as the necessary. -/
theorem pure_good_needs_in_itself_reading :
    ∃ (ex : Unit → Bool → Nat → Prop),
      (∀ t, ex () true t) ∧ ¬ ∀ w t, ex () w t :=
  ⟨fun _ w _ => w = true, fun _ => rfl, fun h => by simpa using h false 0⟩

end Good

end Avicenna
