import Spinoza.Theology
import Spinoza.Necessity

/-! P9, P10, P19, P20, P24, P34, P35: reality, essence, existence, power. -/

namespace Spinoza

/-! ### P9: more reality, more attributes -/

/-- D4, which the demonstration cites, does not mention reality. With a measure
of reality left open, one of two substances with the same attributes may have
more of it. -/
theorem p9_needs_measure :
    ∃ (W : World) (reality : W.Thing → Nat) (s t : W.Thing),
      Substance W s ∧ Substance W t ∧ reality s < reality t ∧
      ∀ a, W.has s a ↔ W.has t a :=
  ⟨{ Thing := Bool, Attr := Unit, isIn := Eq, conceivedThrough := Eq,
     causes := fun _ _ => False, has := fun _ _ => True },
   fun b => cond b 1 0, false, true,
   ⟨rfl, rfl, fun _ h => h.symm, fun _ h => h.symm⟩,
   ⟨rfl, rfl, fun _ h => h.symm, fun _ h => h.symm⟩,
   Nat.zero_lt_one, fun _ => Iff.rfl⟩

/-! ### P10: each attribute is conceived through itself -/

variable {W : World}

/-- If an attribute, as something conceivable, just is its substance, then D3
gives P10. -/
theorem p10_by_identity (thing : W.Attr → W.Thing) {s : W.Thing} {a : W.Attr}
    (hs : Substance W s) (e : thing a = s) :
    ∀ y, W.conceivedThrough (thing a) y → y = thing a := by
  intro y h
  rw [e] at h ⊢
  exact hs.2.2.2 y h

/-- But if different attributes are also different conceivable things, that
identification allows each substance only one. -/
theorem identified_attributes_collapse (thing : W.Attr → W.Thing)
    (distinct : ∀ a b, thing a = thing b → a = b)
    (identity : ∀ s a, Substance W s → W.has s a → thing a = s) :
    OneAttribute W :=
  fun s a b hs ha hb =>
    distinct a b ((identity s a hs ha).trans (identity s b hs hb).symm)

/-! ### P19, P20, P34: necessary existence, essence, power -/

/-- P20 and P34, if essence, existence and power are read as propositions that
vary from world to world: any two that hold in every world are the same one. -/
theorem necessary_coincide {World : Type} (p q : World → Prop)
    (hp : ∀ w, p w) (hq : ∀ w, q w) : p = q :=
  funext fun w => propext ⟨fun _ => hq w, fun _ => hp w⟩

/-- So the reading proves too much: God's essence is then identical with the
existence of anything that exists necessarily, such as P21's infinite modes. -/
theorem essence_is_any_necessary_existence (F : Frame) (essence : F.World → Prop)
    (he : ∀ w, essence w) (m : F.Mode) (hm : ∀ w, F.existsIn w m) :
    essence = fun w => F.existsIn w m :=
  necessary_coincide _ _ he hm

/-! ### P24: the essence of what God produces does not involve existence -/

/-- If "involves existence" means "exists in every world", P33 refutes P24:
whatever actually exists, exists in every world. -/
theorem p24_modal_clash {F : Frame} (n : Necessitarian F) {w : F.World}
    {m : F.Mode} (h : F.existsIn w m) : ∀ v, F.existsIn v m :=
  fun v => (n w v m).mp h

/-- So D1 must be about essence alone. It then needs a premise: what exists by
its own essence is not caused by another. -/
theorem p24 (involves : W.Thing → Prop)
    (own : ∀ x y, involves x → W.causes y x → y = x)
    {g x : W.Thing} (h : W.causes g x) (ne : g ≠ x) : ¬ involves x :=
  fun i => ne (own x g i h)

/-- D1 by itself does not exclude a caused thing whose essence involves
existence. -/
theorem d1_allows_caused_self_cause :
    ∃ (W : World) (involves : W.Thing → Prop) (g x : W.Thing),
      involves x ∧ W.causes g x ∧ g ≠ x :=
  ⟨creation Unit, fun _ => True, none, some (), trivial, rfl,
   fun h => Option.some_ne_none () h.symm⟩

/-! ### P35: whatever is in God's power exists -/

/-- "In God's power" read as: exists in some possible world. -/
def PowerRealised (F : Frame) : Prop :=
  ∀ m w, (∃ v, F.existsIn v m) → F.existsIn w m

/-- On that reading P35 is P33, with no premises either way. -/
theorem p35_iff_necessitarian (F : Frame) : PowerRealised F ↔ Necessitarian F :=
  ⟨fun h w v m => ⟨fun hw => h m v ⟨w, hw⟩, fun hv => h m w ⟨v, hv⟩⟩,
   fun n m w ⟨v, hv⟩ => (n v w m).mp hv⟩

end Spinoza
