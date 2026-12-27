import Clarke.Basic

/-! # Propositions IX and XII: liberty, moral necessity, foreknowledge

*Demonstration* (1705), Prop. IX: the self-existent cause is "a being indued with
liberty and choice"; "intelligence without liberty is really ... no intelligence
at all ... To act necessarily is really and properly not to act at all, but only
to be acted upon." The fatalist's regress of causes of volitions "really proves
the direct contrary": since an infinite series of dependents is a contradiction,
some being has "in itself a principle of acting". Against Spinoza, if the cause
were a necessary agent "nothing which is not, could possibly have been". The world
is arbitrary: the number and direction of the planets "might have been greater or
less", from west to east when comets show it need not have been.

Prop. XII: God "must of necessity ... do always what he knows to be fittest": "a
moral necessity ... consistent with the most perfect liberty"; "he cannot but do
always what is best and wisest in the whole".

On foreknowledge (Prop. X): "bare fore-knowledge has no influence at all"; "the
certainty of fore-knowledge does not cause the certainty of things". "The
necessity of the will's being determined by the last judgment of the
understanding ... is only a necessity upon supposition."

Leibniz–Clarke correspondence (Bennett's edition): Clarke's Third Reply: where
options are "absolutely equal and indifferent, God's will can freely choose ... and
his ability to do this is a perfection in him"; Leibniz's Fourth Paper §§1-3: "When
two options are absolutely indifferent ... there is no choice"; God "never produces
such a thing as three indiscernible particles". Clarke's Fifth Reply: "hypothetical
necessity" and "moral necessity" are "mere figures of speech"; "the true and only
question ... concerning liberty" is whether the source of action is in the agent. -/

namespace Clarke

/-! ### IX. The regress gives a source, not a liberty -/

section Source
variable {α O : Type}

/-- `Can x o`: `x` has the power to do `o`. -/
def HasLiberty (Can : α → O → Prop) (x : α) : Prop := ∃ o o', o ≠ o' ∧ Can x o ∧ Can x o'

/-- "To act necessarily is ... not to act at all": whatever is a cause of
something has power to do otherwise. -/
def AgencyNeedsAlternatives (Agent : α → Prop) (Can : α → O → Prop) : Prop :=
  ∀ x, Agent x → HasLiberty Can x

/-- If the independent source of the series is an agent, and agency needs
alternatives, the source is free. -/
theorem source_is_free {Agent : α → Prop} {Can : α → O → Prop}
    (a : AgencyNeedsAlternatives Agent Can) {g : α} (ag : Agent g) :
    HasLiberty Can g := a g ag

/-- The regress argument alone gives only an independent source. Spinoza's God is
independent and has exactly one thing it can do. -/
theorem independence_not_liberty :
    ∃ (d : Unit → Unit → Prop) (Can : Unit → Bool → Prop),
      Independent d () ∧ ¬ HasLiberty Can () :=
  ⟨fun _ _ => False, fun _ o => o = true, fun _ h => h,
    fun ⟨o, o', ne, ho, ho'⟩ => ne (by simp_all)⟩

/-- So IX turns on the premise that agency needs alternatives, which Spinoza
denies ("causa sive ratio") and Clarke states as a definition. -/
theorem liberty_needs_agency_premise :
    ∃ (Agent : Unit → Prop) (Can : Unit → Bool → Prop),
      Agent () ∧ ¬ AgencyNeedsAlternatives Agent Can :=
  ⟨fun _ => True, fun _ o => o = true, trivial,
    fun a => by
      obtain ⟨o, o', ne, ho, ho'⟩ := a () trivial
      exact ne (by simp_all)⟩

end Source

/-! ### Necessity upon supposition

"A necessity that a man should will a thing, when it is supposed that he does
will it." -/

section Supposition
variable {W : Type}

/-- What is the case is the case (the necessity of the consequence), but this does
not give the necessity of the consequent: `p` may hold at the actual world and fail
at another. -/
theorem consequence_not_consequent :
    ∃ (p : Bool → Prop) (w : Bool), p w ∧ ¬ ∀ w', p w' :=
  ⟨fun w => w = true, true, rfl, fun h => by have := h false; simp at this⟩

end Supposition

/-! ### XII and IX together: moral necessity and arbitrariness

Options `O` with a value `v`. Moral necessity: what God chooses is among the best.
Natural power: every option is in his power. -/

section Best
variable {O : Type} (v : O → Nat)

def IsBest (o : O) : Prop := ∀ o', v o' ≤ v o

/-- With a unique best, moral necessity fixes the choice. -/
theorem unique_best_fixes_choice {c c' : O} (hc : IsBest v c) (hc' : IsBest v c')
    (uniq : ∀ a b, IsBest v a → IsBest v b → a = b) : c = c' := uniq c c' hc hc'

/-- A feature of the world (number of planets, direction of their revolution)
that varies among admissible choices needs two best options that differ in it. -/
theorem arbitrariness_needs_ties {F : Type} (f : O → F) {c c' : O}
    (hc : IsBest v c) (hc' : IsBest v c') (ne : f c ≠ f c') :
    c ≠ c' ∧ IsBest v c ∧ IsBest v c' :=
  ⟨fun e => ne (by rw [e]), hc, hc'⟩

/-- The two premises together. If the choice is necessarily best, and the best is
unique, then every feature of the world is fixed by what is fitting. Clarke's
argument against Spinoza from the arbitrariness of the planets then no longer
shows that things could have been otherwise in the sense of moral possibility; it
shows it only for natural power. To keep it, Clarke needs ties (Third Reply:
indifferent options, and the power to choose among them "is a perfection"),
which Leibniz denies. -/
theorem arbitrary_world_needs_ties {F : Type} (f : O → F)
    (arb : ∃ c c', IsBest v c ∧ IsBest v c' ∧ f c ≠ f c') :
    ¬ ∀ a b, IsBest v a → IsBest v b → a = b :=
  fun uniq =>
    let ⟨c, c', hc, hc', ne⟩ := arb
    ne (by rw [uniq c c' hc hc'])

/-- Leibniz's alternative is consistent: one best, every option still within
natural power, so that the agent has power to do otherwise, and is free in
Clarke's sense and morally necessitated: what he chooses among the best is one
thing. -/
theorem free_and_necessitated :
    ∃ (v : Bool → Nat) (Can : Unit → Bool → Prop),
      HasLiberty Can () ∧ (∀ o, Can () o) ∧ IsBest v true ∧ (∀ o, IsBest v o → o = true) :=
  ⟨fun o => if o then 1 else 0, fun _ _ => True,
    ⟨true, false, by decide, trivial, trivial⟩, fun _ => trivial,
    fun o' => by cases o' <;> simp, fun o h => by have := h true; cases o <;> simp_all⟩

end Best

/-! ### X. Foreknowledge

A world is the state at an earlier time (`Past`) and the outcome at a later time.
The agent is free at the later time if, the past being as it is, either outcome is
possible. God's belief at the earlier time is `bel`. Knowledge is infallible:
what he believes is the outcome. -/

section Foreknowledge
variable {Past : Type}

/-- Worlds that are possible: the past and the outcome. -/
structure Frame (Past : Type) where
  poss : Past → Bool → Prop

def Free (F : Frame Past) : Prop := ∃ p, F.poss p true ∧ F.poss p false

/-- Belief at the earlier time is a *hard* fact if it depends on the past alone.
Then it is fixed when the past is. -/
def Hard (F : Frame Past) (bel : Past → Bool → Bool) : Prop :=
  ∀ p o o', F.poss p o → F.poss p o' → bel p o = bel p o'

def Infallible (F : Frame Past) (bel : Past → Bool → Bool) : Prop :=
  ∀ p o, F.poss p o → bel p o = o

/-- Foreknowledge that is a hard fact removes the alternatives: if what God
believed at the earlier time is settled by the past, and what he believes is
what happens, then given the past only one outcome is possible. -/
theorem hard_foreknowledge_no_alternatives (F : Frame Past) (bel : Past → Bool → Bool)
    (h : Hard F bel) (i : Infallible F bel) {p : Past} {o o' : Bool}
    (ho : F.poss p o) (ho' : F.poss p o') : o = o' := by
  have a := h p o o' ho ho'
  rw [i p o ho, i p o' ho'] at a
  exact a

theorem hard_foreknowledge_is_not_free (F : Frame Past) (bel : Past → Bool → Bool)
    (h : Hard F bel) (i : Infallible F bel) : ¬ Free F :=
  fun ⟨_, ht, hf⟩ => Bool.noConfusion (hard_foreknowledge_no_alternatives F bel h i ht hf)

/-- Clarke's reply stands if belief is *soft*: it depends on the outcome, as "all
things are to him as if they were equally present". Then infallible belief and
alternative outcomes are consistent. -/
theorem soft_foreknowledge_allows_liberty :
    ∃ (F : Frame Unit) (bel : Unit → Bool → Bool), Infallible F bel ∧ Free F :=
  ⟨⟨fun _ _ => True⟩, fun _ o => o, fun _ _ _ => rfl, ⟨(), trivial, trivial⟩⟩

/-- But foreknowledge by inference from what is the case (Clarke's wise man who
"perceives beforehand what that other will do" from his disposition) is a hard
fact: the belief is a function of the past. That reading of "foresight" yields
the necessity Clarke denies, unless the alternative outcomes are denied. -/
theorem foreknowledge_from_the_past_is_hard (F : Frame Past) (g : Past → Bool) :
    Hard F fun p _ => g p :=
  fun _ _ _ _ _ => rfl

theorem foreknowledge_from_the_past_not_free (F : Frame Past) (g : Past → Bool)
    (i : Infallible F fun p _ => g p) : ¬ Free F :=
  hard_foreknowledge_is_not_free F _ (foreknowledge_from_the_past_is_hard F g) i

end Foreknowledge

end Clarke
