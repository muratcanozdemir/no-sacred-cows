/-! §34 to §84: the objections and the replies. -/

namespace Berkeley

/-- §33 to §36: two ideas with every felt mark alike and different authors. What
makes one real is where it comes from. -/
theorem marks_do_not_settle_reality :
    ∃ (vivid : Bool → Bool) (author : Bool → Bool),
      vivid true = vivid false ∧ author true ≠ author false :=
  ⟨fun _ => true, id, rfl, by decide⟩

/-- §41: from pain to fire needs that they are of one kind in this respect. -/
theorem parity_needs_same_kind :
    ∃ (inMind : Bool → Prop), inMind true ∧ ¬ inMind false :=
  ⟨(· = true), rfl, by decide⟩

/-- §42: the same appearance of distance, with the thing outside and not. So the
appearance does not show which. -/
theorem appearance_not_outness {W A : Type} (appears : W → A) (outside : W → Prop)
    (dream wake : W) (same : appears dream = appears wake)
    (inner : ¬ outside dream) (outer : outside wake) :
    ¬ ∃ test : A → Prop, ∀ w, test (appears w) ↔ outside w :=
  fun ⟨_, h⟩ => inner ((h dream).1 (same ▸ (h wake).2 outer))

/-- §45, §48: unperceived by me at times, and never unperceived. -/
theorem other_spirit_keeps :
    ∃ perceives : Bool → Nat → Prop,
      (∃ t, ¬ perceives true t) ∧ ∀ t, ∃ m, perceives m t :=
  ⟨fun m t => m = false ∨ t = 0, ⟨1, by simp⟩, fun _ => ⟨false, Or.inl rfl⟩⟩

/-- §47: parts without end that together stay within one length. In units of
`1/2^n`, the first `n` successive halves come to less than the whole. -/
def halves : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * halves n + 1

theorem endless_parts_not_endless_extent (n : Nat) : halves n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [halves, Nat.pow_succ]; omega

/-- §49: a mind that perceives the extended and is not extended refutes that
whatever is in a mind is its attribute. -/
theorem one_way_of_being_in_refutes_unextended {M Q : Type} (inside : Q → M → Prop)
    (has : M → Q → Prop) (extension : Q) (m : M) (perceived : inside extension m)
    (unextended : ¬ has m extension) : ¬ ∀ q m, inside q m → has m q :=
  fun attribute_only => unextended (attribute_only _ _ perceived)

/-- With two ways of being in, it need not. -/
theorem unextended_needs_two_ways :
    ∃ (byIdea has : Unit → Unit → Prop), byIdea () () ∧ ¬ has () () :=
  ⟨fun _ _ => True, fun _ _ => False, trivial, id⟩

/-- §50: whatever bodies, law and way of being seen yield a course of ideas, the
course of ideas by itself is another account of it. -/
theorem phenomena_without_bodies {W I : Type} (law : W → W) (seen : W → I) (w : W) :
    ∃ ideas : Nat → I, ∀ n, ideas n = seen (Nat.rec w (fun _ x => law x) n) :=
  ⟨_, fun _ => rfl⟩

/-- §60 to §66: a course of ideas with no rule from each to the next. -/
theorem visible_rule_needs_more :
    ∃ s : Nat → Bool, ¬ ∃ f : Bool → Bool, ∀ n, s (n+1) = f (s n) := by
  refine ⟨fun n => decide (n = 2), fun ⟨f, h⟩ => ?_⟩
  have a : false = f false := h 0
  have b : true = f false := h 1
  exact Bool.noConfusion (a.trans b.symm)

/-- With hidden parts there is always a rule, whatever the course of ideas. So
the need for a rule asks for no mechanism in particular. -/
theorem hidden_parts_give_any_course {I : Type} (s : Nat → I) :
    ∃ (law : Nat → Nat) (shows : Nat → I) (start : Nat),
      ∀ n, s n = shows (Nat.rec start (fun _ x => law x) n) := by
  refine ⟨(· + 1), s, 0, fun n => congrArg s ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-- §77, §78: all that any sense could give is ideas; what no sense could give
is not thereby an idea. -/
theorem unsensed_not_ideas :
    ∃ (sensible idea : Bool → Prop), (∀ q, sensible q → idea q) ∧ ∃ q, ¬ idea q :=
  ⟨(· = true), (· = true), fun _ h => h, false, by decide⟩

/-- §79 to §81: something can lack every feature a definition denies it, and be
something. -/
theorem negations_not_nothing :
    ∃ (thinks acts perceived somewhere : Bool → Prop),
      ∃ x, ¬ thinks x ∧ ¬ acts x ∧ ¬ perceived x ∧ ¬ somewhere x :=
  ⟨(· = true), (· = true), (· = true), (· = true), false,
    by decide, by decide, by decide, by decide⟩

end Berkeley
