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

/-- §11: if all that is observed of sizes is which exceeds which, doubling every
size leaves every observation as it was. The absolute size cannot be read off,
and there is one all the while. -/
theorem absolute_size_needs_more_than_comparison {T : Type} (size : T → Nat)
    (t : T) (positive : 0 < size t) :
    (∀ a b, size a < size b ↔ 2 * size a < 2 * size b) ∧ 2 * size t ≠ size t :=
  ⟨fun _ _ => by omega, by omega⟩

/-- §12: how many there are depends on what is counted, and not on the order in
which a mind takes the things up. -/
theorem number_not_from_the_mind {T : Type} (of_kind : T → Bool) (one another : List T)
    (same_things : one.Perm another) : one.countP of_kind = another.countP of_kind :=
  same_things.countP_eq of_kind

/-- §14, §15: eyes that can change places. If whatever can be seen with the true
figure one way can equally be seen with it the other, no rule reads the figure
off what the eyes report. -/
theorem no_privileged_eye (read : Bool × Bool → Bool) :
    ∃ figure reports, (reports = (true, false) ∨ reports = (false, true)) ∧
      (reports.1 = figure ∨ reports.2 = figure) ∧ read reports ≠ figure := by
  refine ⟨!read (true, false), (true, false), .inl rfl, ?_, ?_⟩
  · cases read (true, false) <;> simp
  · cases read (true, false) <;> simp

/-- And yet in each case one of the two eyes is right: that no rule finds the
figure does not show there is none. -/
theorem relativity_refutes_mind_only :
    ∀ figure : Bool, (true, false).1 = figure ∨ (true, false).2 = figure := by decide

end Berkeley
