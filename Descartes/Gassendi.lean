import Descartes.Basic

/-! # Gassendi's Fifth Objections to the fifth Meditation

Haldane and Ross (1912), vol. II, from the archive.org scan (OCR errors corrected by hand;
the objections to the fifth Meditation, §§1 and 2, read in full): "existence is a perfection
neither in God nor in anything else; it is rather that in the absence of which there is no
perfection. This must be so if, indeed, that which does not exist has neither perfection nor
imperfection"; and, on the list of divine perfections, "you must show that existence is not
incompatible with God, in the same way as you prove that being inscribed in a circle is
incompatible with the rhombus." -/

namespace Descartes.Obj5

section Precondition
variable {α : Type} (E : α → Prop)

/-- Gassendi: a thing can be imperfect in a respect only if it exists to be so. -/
def ImperfectIn (P : α → Prop) (x : α) : Prop := E x ∧ ¬ P x

/-- What does not exist is not imperfect in any respect. -/
theorem nonexistent_not_imperfect (x : α) (h : ¬ E x) (P : α → Prop) :
    ¬ ImperfectIn E P x :=
  fun ⟨e, _⟩ => h e

/-- So "supremely perfect" read as "imperfect in no respect" is met by what does not
exist. The step to existence needs existence to be a perfection in Descartes' sense, a
property whose lack is a lack. -/
theorem supreme_perfection_needs_existence_as_perfection :
    ∃ (E : Unit → Prop) (x : Unit), ¬ E x ∧ ∀ P : Unit → Prop, ¬ ImperfectIn E P x :=
  ⟨fun _ => False, (), fun h => h, fun P h => h.1⟩

end Precondition

section Compatibility
/-- Each of two properties may be had, and nothing has both: to list properties of a
nature and conclude it has them all, as of the rhombus and the circle, one must show they
are compatible. -/
theorem listing_properties_needs_compatibility :
    ∃ (P Q : Bool → Prop), (∃ x, P x) ∧ (∃ x, Q x) ∧ ¬ ∃ x, P x ∧ Q x :=
  ⟨fun x => x = true, fun x => x = false, ⟨true, rfl⟩, ⟨false, rfl⟩,
    fun ⟨x, hp, hq⟩ => by simp_all⟩

end Compatibility

end Descartes.Obj5
