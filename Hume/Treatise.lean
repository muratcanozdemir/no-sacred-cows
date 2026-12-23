import Hume.Basic

/-! Arguments of the *Treatise* Book I, Part III, that the *Enquiry* shortens or
leaves out. Text: Gutenberg 4705, 1.3.6 ("Of the inference from the impression to
the idea") and 1.3.14 ("Of the idea of necessary connexion").

Unlike `Induction.lean`, which says what a rule could do in some world, these
models have structure: a store of what is supported by what, a tower of claims,
and a mind that counts. -/

namespace Hume.T

/-! #### 1.3.6: the circle -/

/-- What can be reached from what is given. A rule is its premises and its
conclusion; nothing is reached that rests on nothing. -/
inductive Reach {P : Type} (rules : List (List P × P)) (start : P → Prop) : P → Prop
  | start_ {p} : start p → Reach rules start p
  | step {ps c} : (ps, c) ∈ rules → (∀ p ∈ ps, Reach rules start p) → Reach rules start c

/-- The items of the argument: the remembered constant conjunctions, the
principle that unobserved instances resemble observed ones, an inference from
the one to the unobserved, and a prior fixed before experience. -/
inductive Item | experience | uniformity | inference | prior
  deriving DecidableEq

/-- T 1.3.6: "probability is founded on the presumption of a resemblance betwixt
those objects, of which we have had experience, and those, of which we have had
none; and therefore it is impossible this presumption can arise from
probability." An inference from experience needs the principle; the only
argument offered for the principle is that such inferences have served. -/
def circle : List (List Item × Item) :=
  [([.experience, .uniformity], .inference), ([.inference], .uniformity)]

/-- With experience alone, neither the principle nor any inference is reached. -/
theorem circle_closed :
    ∀ i, Reach circle (fun i => i = .experience) i → i = .experience := by
  intro i h
  induction h with
  | start_ g => exact g
  | @step ps c mem _ ih =>
    simp [circle] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (ih .uniformity (by simp)) (by decide)
    · exact absurd (ih .inference (by simp)) (by decide)

/-- So the principle is not reached from experience by these rules. -/
theorem uniformity_unreached : ¬ Reach circle (fun i => i = .experience) .uniformity :=
  fun h => by cases circle_closed _ h

/-- Granted the principle, inference follows. This is what Hume says the mind
does: it supposes without proving. -/
theorem inference_if_supposed :
    Reach circle (fun i => i = .experience ∨ i = .uniformity) .inference :=
  .step (ps := [.experience, .uniformity]) (by simp [circle]) fun p hp => by
    simp at hp; rcases hp with rfl | rfl <;> exact .start_ (by simp)

/-- A prior, settled before any experience, breaks the circle only if something
leads from it to the principle. Without such a rule the circle stands (Millican's
gap in Section IV, the third kind of argument). -/
theorem prior_alone_is_idle :
    ¬ Reach circle (fun i => i = .experience ∨ i = .prior) .uniformity := by
  intro h
  have closed : ∀ i, Reach circle (fun i => i = .experience ∨ i = .prior) i →
      i = .experience ∨ i = .prior := by
    intro i h
    induction h with
    | start_ g => exact g
    | @step ps c mem _ ih =>
      simp [circle] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih .uniformity (by simp) with h | h <;> cases h
      · rcases ih .inference (by simp) with h | h <;> cases h
  rcases closed _ h with h | h <;> cases h

/-- With the missing rule the prior is enough. The premise that does the work is
that a prior, plus experience, supports the principle: exactly what Hume's
dilemma does not consider. -/
theorem prior_with_rule :
    Reach (([.experience, .prior], .uniformity) :: circle)
      (fun i => i = .experience ∨ i = .prior) .inference := by
  refine .step (ps := [.experience, .uniformity]) (by simp [circle]) fun p hp => ?_
  simp at hp
  rcases hp with rfl | rfl
  · exact .start_ (by simp)
  · exact .step (ps := [.experience, .prior]) (by simp) fun p hp => by
      simp at hp; rcases hp with rfl | rfl <;> exact .start_ (by simp)

/-! #### 1.3.6: the regress of powers -/

/-- A claim at each level; the claim at level `k` is supported by the claim at
level `k + 1` and by nothing else, as in "your answer gives still occasion to a
new question of the same kind, even in infinitum". -/
inductive Grounded (stop : Nat → Prop) : Nat → Prop
  | stop {k} : stop k → Grounded stop k
  | next {k} : Grounded stop (k + 1) → Grounded stop k

/-- If no level stops, no level is grounded: every derivation is finite. -/
theorem regress_ungrounded (stop : Nat → Prop) (none : ∀ k, ¬ stop k) :
    ∀ k, ¬ Grounded stop k := by
  intro k h
  induction h with
  | stop s => exact none _ s
  | next _ ih => exact ih

/-- One level that is held without being argued for grounds every level below
it. The dispute is then whether Hume's custom is such a stop. -/
theorem stop_grounds_below (stop : Nat → Prop) (m : Nat) (h : stop m) :
    ∀ d k, k + d = m → Grounded stop k := by
  intro d
  induction d with
  | zero => intro k hk; simp at hk; subst hk; exact .stop h
  | succ d ih => intro k hk; exact .next (ih (k + 1) (by omega))

/-! #### 1.3.14: the repetition adds nothing to the objects -/

/-- What is present to the senses at one instance: two objects with their
qualities, and their contiguity and succession. -/
structure Instance where
  cause : Nat
  effect : Nat

/-- What the objects present in a run of instances: the pairs seen. -/
def present (run : List Instance) : Instance → Prop := fun i => i ∈ run

/-- "From the mere repetition of any past impression, even to infinity, there
never will arise any new original idea": a run of the same instance repeated
presents what one instance presents. -/
theorem repetition_presents_nothing_new (i : Instance) (n : Nat) :
    present (List.replicate (n + 1) i) = present [i] := by
  funext j
  simp [present, List.mem_replicate]

/-- A mind with a habit: the strength of its determination to pass from the cause
to the effect grows with the number of instances it has seen. -/
def determination (run : List Instance) : Nat := run.length

/-- The objects in one run and in a hundred repetitions present the same thing;
the mind's determination differs. This is where Hume places necessity: "nothing
but an internal impression of the mind". -/
theorem necessity_is_in_the_mind (i : Instance) :
    present (List.replicate 1 i) = present (List.replicate 100 i) ∧
    determination (List.replicate 1 i) < determination (List.replicate 100 i) := by
  refine ⟨?_, by simp [determination]⟩
  have a := repetition_presents_nothing_new i 0
  have b := repetition_presents_nothing_new i 99
  exact a.trans b.symm

/-- That argument assumes that the instances are independent: "the one might
have existed and communicated motion, though the other never had been in being".
If an instance could carry traces of the others, a repetition could present more:
here the second instance contains a record of the first. -/
theorem needs_independent_instances :
    ∃ (present' : List Nat → Nat → Prop),
      present' [0] ≠ present' [0, 0] :=
  ⟨fun run n => n ∈ run ∨ (n = 1 ∧ 2 ≤ run.length), fun h => by
    have := congrFun h 1
    simp at this⟩

/-! #### 1.3.14: no idea of power in the deity either -/

/-- The occasionalist argument. If every idea has an impression it copies and no
impression contains power, then no idea of power is had, of body, of mind or of
God. -/
theorem no_power_anywhere {P : Type} (idea impression containsPower : P → Prop)
    (copy : Copy idea impression) (none : ∀ p, impression p → ¬ containsPower p) :
    ∀ p, idea p → ¬ containsPower p :=
  fun p h => none p (copy p h)

/-- It needs the copy principle. Without it an idea of power may be given to the
deity directly, as the Cartesians say it is. -/
theorem no_power_needs_copy :
    ∃ (idea impression containsPower : Bool → Prop),
      (∀ p, impression p → ¬ containsPower p) ∧ ∃ p, idea p ∧ containsPower p :=
  ⟨fun _ => True, fun _ => False, fun p => p = true, fun _ h => h.elim, true, trivial, rfl⟩

end Hume.T
