import Descartes.Basic

/-! Longer forms of arguments, with each step the text gives. -/

namespace Descartes

/-- ¶3 of II. To conceive "I exist" is to think it, and "I assuredly existed,
since I was persuaded". -/
theorem D2.a4_text {W : Type} (conceives thinks exists_ : W → Prop)
    (act : ∀ w, conceives w → thinks w) (presupposed : ∀ w, thinks w → exists_ w) :
    SelfVerifying conceives exists_ :=
  fun w h => presupposed w (act w h)

/-- Ideas "not referred to any object beyond them" claim nothing about one, and
what claims nothing cannot be false. Judgments refer. -/
theorem D3.a4_text {M : Type} (idea judgment refers false_ : M → Prop)
    (alone : ∀ m, idea m → ¬ refers m) (falsity : ∀ m, false_ m → refers m)
    (judges : ∀ m, judgment m → refers m) :
    (∀ m, idea m → ¬ false_ m) ∧ ∀ m, false_ m → ¬ idea m ∧ (judgment m → refers m) :=
  have n : ∀ m, idea m → ¬ false_ m := fun m i f => alone m i (falsity m f)
  ⟨n, fun m f => ⟨fun i => n m i f, judges m⟩⟩

/-- A cause of the idea of the unity gives the ideas of all that is united, and
a cause has what it gives the idea of. So one cause has them all. -/
theorem D3.a20_text {Feature Cause : Type} (givesUnity : Cause → Prop)
    (gives has : Cause → Feature → Prop) (some_ : ∃ c, givesUnity c)
    (embrace : ∀ c, givesUnity c → ∀ f, gives c f) (principle : ∀ c f, gives c f → has c f) :
    ∃ c, ∀ f, has c f :=
  let ⟨c, h⟩ := some_
  ⟨c, fun f => principle c f (embrace c h f)⟩

end Descartes
