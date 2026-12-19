import Kant.Basic

/-! Longer forms of arguments, with each step the text gives. -/

namespace Kant

/-- §I ¶10. The dealer's duty asks for a fixed price and so does his advantage.
Then the act that agrees with duty may be done with no thought of duty. -/
theorem K1.a6_two_reasons : ∃ (required pays fromDuty : Bool → Prop),
    (∀ a, required a ↔ pays a) ∧ ∃ a, required a ∧ pays a ∧ ¬ fromDuty a :=
  ⟨(· = true), (· = true), fun _ => False, fun _ => Iff.rfl, true, rfl, rfl, id⟩

/-- §II ¶52 note. Duty forbids refusing all help, someone would consent to it,
and the old rule forbids only what one would not consent to. -/
theorem K2.a26_text {Act : Type} (duty rule mind : Act → Prop) (refuse : Act)
    (golden : ∀ a, rule a ↔ mind a) (benevolence : duty refuse) (consents : ¬ mind refuse) :
    ¬ ∀ a, duty a → rule a :=
  fun h => consents ((golden _).1 (h _ benevolence))

/-- §III ¶31. To take a motive from the intelligible world would be to claim to
know an object there; only what is sensible is known. -/
theorem K3.a10_text {T : Type} (sensible known borrowed : T → Prop)
    (claims : ∀ t, borrowed t → known t) (only : ∀ t, known t → sensible t) :
    ∀ t, ¬ sensible t → ¬ borrowed t :=
  fun t n b => n (only t (claims t b))

/-- §III ¶38. That the law interests cannot be explained, since its cause is no
object of experience; and to bind because it interests would be heteronomy, which
gives no moral law. -/
theorem K3.a12_text {C E : Type} (knowable : C → E → Prop) (experienced : C → Prop)
    (byInterest heteronomous moralLaw : Prop)
    (fromExperience : ∀ c e, knowable c e → experienced c) (reason : C) (interest : E)
    (pure_ : ¬ experienced reason) (h : byInterest → heteronomous)
    (never : heteronomous → ¬ moralLaw) (law : moralLaw) :
    ¬ knowable reason interest ∧ ¬ byInterest :=
  ⟨fun k => pure_ (fromExperience _ _ k), fun b => never (h b) law⟩

end Kant
