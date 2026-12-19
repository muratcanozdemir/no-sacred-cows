/-! §9 to §20: primary qualities, matter and its support, and what could show
that bodies exist. -/

namespace Berkeley

/-- §10 as it should run, and as §99 has it: whatever is extended has colour,
and whatever has colour is in a mind. -/
theorem extended_in_mind {X : Type} (extended coloured inMind : X → Prop)
    (never_apart : ∀ x, extended x → coloured x) (secondary : ∀ x, coloured x → inMind x) :
    ∀ x, extended x → inMind x :=
  fun x h => secondary x (never_apart x h)

/-- The converse, "where the other sensible qualities are, there must these be
also" (§10), leaves an extended thing with no colour, outside any mind. -/
theorem converse_refutes_mind_only :
    ∃ extended coloured inMind : Bool → Prop,
      (∀ x, coloured x → extended x) ∧ (∀ x, coloured x → inMind x) ∧
      ∃ x, extended x ∧ ¬ inMind x :=
  ⟨fun _ => True, (· = true), (· = true), fun _ _ => trivial, fun _ h => h,
    false, trivial, by decide⟩

/-- §11: great and small relative to a standard. A thing can have a settled size
and be, of itself, neither great nor small. -/
theorem sized_but_not_great :
    ∃ size : Unit → Nat, size () = 5 ∧
      (∃ unit, unit < size ()) ∧ (∃ unit, size () < unit) :=
  ⟨fun _ => 5, rfl, ⟨1, by decide⟩, ⟨10, by decide⟩⟩

/-- §12: the number depends on the unit chosen, and is fixed once it is. No mind
enters the count. -/
theorem unit_relativity_not_mental :
    ∃ count : Nat → Nat, count 36 = 1 ∧ count 12 = 3 ∧ count 1 = 36 :=
  ⟨(36 / ·), rfl, rfl, rfl⟩

/-- §14: that a thing looks different to two eyes does not show that it has no
definite figure of its own. -/
theorem relativity_refutes_mind_only :
    ∃ (true_figure : Nat) (looks : Bool → Nat), looks true ≠ looks false ∧
      looks true = true_figure :=
  ⟨1, fun e => if e then 1 else 2, by decide, rfl⟩

/-- §15: the same appearances with different figures behind them, so sense does
not say which is the object's. -/
theorem sense_does_not_say_which {W A : Type} (appears : W → A) (figure : W → Nat)
    (v w : W) (same : appears v = appears w) (differ : figure v ≠ figure w) :
    ¬ ∃ read : A → Nat, ∀ u, read (appears u) = figure u :=
  fun ⟨read, h⟩ => differ (by rw [← h v, ← h w, same])

/-- §16: the relation of support has models. That we have no picture of it does
not make it inconsistent. -/
theorem support_has_a_model :
    ∃ (supports : Bool → Nat → Prop), (∀ a, ∃ s, supports s a) ∧ ∃ s, ∀ a, ¬ supports s a :=
  ⟨fun s _ => s = true, fun _ => ⟨true, rfl⟩, false, fun _ h => Bool.noConfusion h⟩

/-- §18: ten situations with the same ideas, bodies in nine. The ideas entail
nothing, and it would still be a good bet. -/
theorem likely_not_certain :
    ∃ body : Fin 10 → Bool, (∃ w, body w = false) ∧
      ((List.finRange 10).filter body).length = 9 :=
  ⟨fun w => w.val != 0, ⟨0, rfl⟩, by decide⟩

/-- §19: if each mind's ideas come from one body, however it acts, the minds
agree. Without it nothing makes them agree. -/
theorem common_source_not_idle {B I : Type} (act : B → I) (b : B) (seen : Bool → I)
    (both : ∀ m, seen m = act b) : seen true = seen false :=
  (both true).trans (both false).symm

/-- §20: if the reasons one has depend only on one's ideas, a world with bodies
and one without give the same reasons. -/
theorem same_reasons {W I R : Type} (ideas : W → I) (reasons : I → R) (v w : W)
    (same : ideas v = ideas w) : reasons (ideas v) = reasons (ideas w) :=
  congrArg reasons same

/-- If what warrants a belief includes where it came from, the same ideas need
not give the same warrant. -/
theorem outer_warrant_refutes_same_reasons :
    ∃ (ideas : Bool → Unit) (warrant : Bool → Bool),
      ideas true = ideas false ∧ warrant true ≠ warrant false :=
  ⟨fun _ => (), id, rfl, by decide⟩

end Berkeley
