/-! Longer forms of arguments, with each step the text gives. -/

namespace Locke

/-- §11. A part of oneself is what one is conscious in; a hand cut off is not;
and the deeds one can be conscious of are unchanged. -/
theorem severed_hand {Part Deed : Type} (felt part : Part → Prop) (before after : Deed → Prop)
    (self : ∀ p, part p ↔ felt p) (hand : Part) (cut : ¬ felt hand)
    (memory : ∀ d, after d ↔ before d) : ¬ part hand ∧ ∀ d, after d ↔ before d :=
  ⟨fun h => cut ((self _).1 h), memory⟩

/-- §15. The same consciousness makes the same person; the body goes to making
the man, and the body is another. -/
theorem prince_and_cobbler {H B M : Type} (mind : H → M) (body : H → B)
    (samePerson sameMan : H → H → Prop)
    (person : ∀ a b, mind a = mind b → samePerson a b) (man : ∀ a b, sameMan a b → body a = body b)
    {prince after : H} (kept : mind prince = mind after) (other : body prince ≠ body after) :
    samePerson prince after ∧ ¬ sameMan prince after :=
  ⟨person _ _ kept, fun h => other (man _ _ h)⟩

/-- §21. Three accounts of a man: the soul, the living body, or the two
together. On each there is one man with two streams of consciousness, so on none
is being the same man enough for being the same person. -/
theorem no_account_of_man_gives_the_person :
    ∃ (soul body stream : Bool → Bool),
      (soul true = soul false ∧ stream true ≠ stream false) ∧
      (body true = body false ∧ stream true ≠ stream false) ∧
      ((soul true, body true) = (soul false, body false) ∧ stream true ≠ stream false) :=
  ⟨fun _ => true, fun _ => true, id, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, rfl, by decide⟩

end Locke
