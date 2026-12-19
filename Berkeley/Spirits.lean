/-! §27, §135 to §153: spirits, immortality, God and evil. -/

namespace Berkeley

/-- §27, §138: if an idea could be like a spirit only by being active, and no
idea is, none is like a spirit. -/
theorem no_idea_of_spirit {T : Type} (idea spirit active : T → Prop) (like : T → T → Prop)
    (passive : ∀ i, idea i → ¬ active i) (only : ∀ i s, spirit s → like i s → active i)
    (i s : T) (hi : idea i) (hs : spirit s) : ¬ like i s :=
  fun h => passive i hi (only i s hs h)

/-- If a spirit has any quality besides its activity, an idea may share it. -/
theorem no_likeness_needs_bare_activity :
    ∃ (has : Bool → Bool → Prop), has true false ∧ has false false ∧
      has false true ∧ ¬ has true true :=
  ⟨fun t q => q = false ∨ t = false, Or.inl rfl, Or.inl rfl, Or.inr rfl, by decide⟩

/-- §141: what has no parts can still be destroyed, unless nature destroys only
by dividing. -/
theorem immortal_needs_only_dividing :
    ∃ exists_at : Nat → Unit → Prop, exists_at 0 () ∧ ¬ exists_at 1 () :=
  ⟨fun t _ => t = 0, rfl, by decide⟩

/-- §145: the same ideas with another spirit behind them and with none. -/
theorem other_minds_not_entailed :
    ∃ (ideas : Bool → Unit) (another : Bool → Prop),
      ideas true = ideas false ∧ another true ∧ ¬ another false :=
  ⟨fun _ => (), (· = true), rfl, rfl, by decide⟩

/-- §151 to §153: a rule as general and simple as any, under which there is no
pain. Generality alone does not require it. -/
theorem general_laws_not_need_pain :
    ∃ (law : Nat → Nat) (pain : Nat → Prop), (∀ n, law n = n) ∧ ∀ n, ¬ pain (law n) :=
  ⟨id, fun _ => False, fun _ => rfl, fun _ => id⟩

end Berkeley
