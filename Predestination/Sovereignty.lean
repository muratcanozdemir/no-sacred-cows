/-! The decree and the will: Westminster III and IX, Trent 6, Aquinas I q.19 a.8, Dositheus 3.

Westminster III.1: God "did ... freely, and unchangeably ordain whatsoever comes to pass: yet
so, as thereby neither is God the author of sin, nor is violence offered to the will of the
creatures; nor is the liberty or contingency of second causes taken away, but rather
established." IX.1: the will "is neither forced, nor, by any absolute necessity of nature,
determined to good, or evil". Trent 6, canons 4–6: free will "moved and excited by God"
cooperates and "cannot refuse its consent, if it would" is anathema; "it is not in man's power
to make his ways evil" and God works evil "not permissively only" is anathema. Aquinas I q.19 a.8:
the divine will "imposes necessity on some things willed but not on all", because "God prepared
contingent causes for them, it being His will that they should happen contingently". -/

namespace Predestination.Sovereignty

/-- A frame: the worlds, what God's decree leaves possible (`decreed`), what the creature's own
nature leaves possible (`power`), and what it does (`act`). -/
structure Frame where
  World : Type
  decreed : World → World → Prop
  power : World → World → Prop
  act : World → Prop

/-- Westminster III.1: the decree fixes what comes to pass: at every world decree-compatible with
`w`, the act is as it is at `w`. -/
def DecreeFixes (F : Frame) : Prop :=
  ∀ w v, F.decreed w v → (F.act v ↔ F.act w)

/-- Libertarian freedom: the creature could have done otherwise, with the decree as it is. -/
def OtherwiseUnderDecree (F : Frame) (w : F.World) : Prop :=
  ∃ v, F.decreed w v ∧ (F.act v ↔ ¬ F.act w)

/-- The decree fixing the act and the creature being able to do otherwise under that decree
cannot both hold. -/
theorem decree_excludes_open_under_decree (F : Frame) (h : DecreeFixes F) (w : F.World) :
    ¬ OtherwiseUnderDecree F w := by
  rintro ⟨v, hd, hv⟩
  have := h w v hd
  by_cases ha : F.act w
  · have := (this.2 ha); have := hv.1 this; exact this ha
  · have h2 := hv.2 ha; have := this.1 h2; exact ha this

/-- Compatibilist freedom (Westminster IX.1: neither forced nor determined by absolute
necessity of nature): the act is done from the creature's own nature, which does not exclude
that a decree fixes it. A model where the decree fixes the act and the act is within the
creature's power. -/
theorem decree_with_voluntary_act :
    ∃ F : Frame, DecreeFixes F ∧ ∀ w v, F.decreed w v → F.power w v := by
  refine ⟨⟨Unit, fun _ _ => True, fun _ _ => True, fun _ => True⟩, ?_, ?_⟩
  · intro w v _; exact Iff.rfl
  · intro w v _; exact trivial

/-- Trent canon 4 with Westminster III.1: the creature "can refuse" if "can" is a power that
reaches beyond what the decree leaves open, and the decree still fixes the act. This is
Aquinas's divided and composed sense; it makes both canons true. -/
theorem refusal_in_power_not_in_decree :
    ∃ F : Frame, DecreeFixes F ∧
      ∃ w v, F.power w v ∧ ¬ F.decreed w v ∧ (F.act v ↔ ¬ F.act w) := by
  refine ⟨⟨Bool, fun w v => w = v, fun _ _ => True, fun w => w = true⟩, ?_, ?_⟩
  · intro w v h; rw [h]
  · exact ⟨true, false, trivial, fun h => absurd h (by decide), by decide⟩

/-! ### The decree and authorship of sin -/

/-- "Ordain" (Westminster III.1) and "author" (Trent canon 6: God works evil "properly, and of
Himself"): a decree that fixes every act does not settle whether God is the proper cause of it.
Both are consistent with `DecreeFixes`: one model where God is the proper cause of the act, and
one where He is not. So "God ordains whatsoever comes to pass" and "God is not the author of
sin" are jointly consistent exactly if ordaining is not proper causing, and Trent canon 6's
anathema falls on the other reading. -/
theorem decree_does_not_settle_authorship :
    (∃ (F : Frame) (cause : F.World → Prop), DecreeFixes F ∧ ∀ w, cause w ↔ F.act w) ∧
    (∃ (F : Frame) (cause : F.World → Prop), DecreeFixes F ∧ ∀ w, ¬ cause w) := by
  refine ⟨⟨⟨Unit, fun _ _ => True, fun _ _ => True, fun _ => True⟩, fun _ => True, ?_, ?_⟩,
          ⟨⟨Unit, fun _ _ => True, fun _ _ => True, fun _ => True⟩, fun _ => False, ?_, ?_⟩⟩
  · intro w v _; exact Iff.rfl
  · intro w; exact Iff.rfl
  · intro w v _; exact Iff.rfl
  · intro w h; exact h

end Predestination.Sovereignty
