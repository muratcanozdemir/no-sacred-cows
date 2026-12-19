import Hume.Basic

/-! Longer forms of arguments, with each step the text gives. -/

namespace Hume

/-- §7 ¶59. The idea copies an impression; the instances give no new quality to
copy; what repetition adds is the mind's transition; so that is what it
copies. -/
theorem H7.a7_text {S : Type} (source inObjects felt : S → Prop)
    (copy : ∃ s, source s) (where_ : ∀ s, source s → inObjects s ∨ felt s)
    (nothingNew : ∀ s, ¬ (source s ∧ inObjects s)) : ∃ s, source s ∧ felt s :=
  let ⟨s, h⟩ := copy
  ⟨s, h, (where_ s h).resolve_left fun o => nothingNew s ⟨h, o⟩⟩

end Hume
