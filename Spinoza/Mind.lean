import Spinoza.Essence

/-! Part II, propositions 6 to 13: thought, essence, mind and body.
Checked against the Elwes translation. P7 itself is in `Parallel.lean`. -/

namespace Spinoza

/-! ### P6: no causation across attributes -/

structure Attributed where
  Mode : Type
  Attr : Type
  attrOf : Mode → Attr
  /-- `involves m a`: the concept of m involves attribute a. -/
  involves : Mode → Attr → Prop
  causes : Mode → Mode → Prop

variable (A : Attributed)

/-- A4: the concept of an effect involves what the concept of its cause does. -/
def InheritsFromCause : Prop :=
  ∀ x y a, A.causes x y → A.involves x a → A.involves y a

/-- Each mode's concept involves its own attribute. -/
def InvolvesOwn : Prop := ∀ m, A.involves m (A.attrOf m)

/-- And no other. P10 says this of attributes; P6 needs it of modes. -/
def InvolvesOnlyOwn : Prop := ∀ m a, A.involves m a → a = A.attrOf m

variable {A : Attributed}

theorem p6 (a4 : InheritsFromCause A) (own : InvolvesOwn A)
    (only : InvolvesOnlyOwn A) {x y : A.Mode} (h : A.causes x y) :
    A.attrOf x = A.attrOf y :=
  only y _ (a4 x y _ h (own x))

/-- A mode that also involves a second attribute can be caused across. -/
theorem p6_needs_only_own :
    ∃ A : Attributed, InheritsFromCause A ∧ InvolvesOwn A ∧
      ∃ x y, A.causes x y ∧ A.attrOf x ≠ A.attrOf y :=
  ⟨{ Mode := Bool, Attr := Bool, attrOf := id,
     involves := fun m a => m = true ∨ a = m,
     causes := fun x y => x = false ∧ y = true },
   fun _ _ _ h _ => Or.inl h.2, fun _ => Or.inr rfl,
   false, true, ⟨rfl, rfl⟩, Bool.noConfusion⟩

/-! ### P3 and P7: ideas of the modes of every attribute -/

/-- Suppose each mode of each attribute has its own idea (P3), and there are two
attributes with modes. Then the ideas of one attribute's modes are not all the
ideas there are. -/
theorem thought_exceeds {Attr Idea : Type} {Mode : Attr → Type}
    (idea : (a : Attr) → Mode a → Idea)
    (distinct : ∀ a b (x : Mode a) (y : Mode b), idea a x = idea b y → a = b)
    {a b : Attr} (ne : a ≠ b) (y : Mode b) :
    ¬ ∀ i, ∃ x : Mode a, idea a x = i := by
  intro onto
  obtain ⟨x, h⟩ := onto (idea b y)
  exact ne (distinct a b x y h)

/-! ### P10: substance does not belong to the essence of man -/

/-- D2, read through existence alone: each is there exactly when the other is. -/
def OfTheEssence (F : Frame) (e x : F.Mode) : Prop :=
  ∀ w, F.existsIn w e ↔ F.existsIn w x

theorem p10 {F : Frame} {god man : F.Mode} (necessary : ∀ w, F.existsIn w god)
    (contingent : ∃ w, ¬ F.existsIn w man) : ¬ OfTheEssence F god man :=
  fun h =>
    let ⟨w, hw⟩ := contingent
    hw ((h w).mp (necessary w))

/-- Under I, P33 the premise the demonstration takes from II, A1 is false of
any man who ever exists, if "may not exist" means "in some possible world". -/
theorem a1_clash {F : Frame} (n : Necessitarian F) {man : F.Mode} {w : F.World}
    (actual : F.existsIn w man) : ¬ ∃ v, ¬ F.existsIn v man :=
  fun ⟨v, hv⟩ => hv (p24_modal_clash n actual v)

/-- And any two things that exist pass this reading of D2. So D2 needs its
"nor be conceived" clause to do work that existence cannot. -/
theorem d2_collapses {F : Frame} (n : Necessitarian F) {e x : F.Mode}
    {w : F.World} (he : F.existsIn w e) (hx : F.existsIn w x) :
    OfTheEssence F e x :=
  fun v => ⟨fun _ => p24_modal_clash n hx v, fun _ => p24_modal_clash n he v⟩

/-! ### P13: the object of the human mind is the body -/

/-- Premises as the demonstration uses them: the mind perceives what happens in
its object (P9 corollary, P12), and it perceives the affections of this body
(A4). `occursIn f x`: affection f takes place in x. -/
theorem p13 {Thing Affection : Type} (occursIn : Affection → Thing → Prop)
    (perceives : Affection → Prop) {object body : Thing}
    (only_object : ∀ f, perceives f → occursIn f object)
    (a4 : ∃ f, occursIn f body ∧ perceives f)
    (one_subject : ∀ f x y, occursIn f x → occursIn f y → x = y) :
    object = body :=
  let ⟨f, hb, hp⟩ := a4
  one_subject f _ _ (only_object f hp) hb

/-- If what happens in a body also happens in a larger body containing it, the
premises fit a mind whose object is the larger one. -/
theorem p13_needs_one_subject :
    ∃ (occursIn : Unit → Bool → Prop) (perceives : Unit → Prop)
      (object body : Bool),
      (∀ f, perceives f → occursIn f object) ∧
      (∃ f, occursIn f body ∧ perceives f) ∧ object ≠ body :=
  ⟨fun _ _ => True, fun _ => True, true, false, fun _ _ => trivial,
   ⟨(), trivial, trivial⟩, Bool.noConfusion⟩

end Spinoza
