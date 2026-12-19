/-! The Introduction, and what §10 takes from it.

A thing, or an idea, is what qualities it has. To conceive a thing with an idea
is for the two to agree in the qualities attended to. -/

namespace Berkeley

variable {Q I : Type}

/-- The idea `i`, attended to in the respects `attends i`, stands for `thing`. -/
def StandsFor (has attends : I → Q → Prop) (i : I) (thing : Q → Prop) : Prop :=
  ∀ q, attends i q → (thing q ↔ has i q)

/-- §10 made exact. Suppose every idea of extension has colour. Then no
colourless extended thing can be conceived just when colour is attended to
whenever extension is. What ideas cannot be without settles nothing; what they
cannot be *considered* without does. -/
theorem inseparable_iff_attention (has attends : I → Q → Prop) (ext col : Q)
    (inseparable : ∀ i, has i ext → has i col)
    (shown : ∀ i, attends i ext → has i ext) :
    (∀ i thing, attends i ext → StandsFor has attends i thing → thing ext → thing col) ↔
      (∀ i, attends i ext → attends i col) := by
  constructor
  · intro h i hi
    apply Classical.byContradiction
    intro hc
    have stands : StandsFor has attends i (fun q => has i q ∧ q ≠ col) :=
      fun q hq => ⟨fun a => a.1, fun a => ⟨a, fun e => hc (e ▸ hq)⟩⟩
    have ne : ext ≠ col := fun e => hc (e ▸ hi)
    exact (h i _ hi stands ⟨shown i hi, ne⟩).2 rfl
  · intro h i thing hi stands _
    exact (stands col (h i hi)).2 (inseparable i (shown i hi))

/-- An idea of a coloured extended thing, considered only as extended, stands for
an extended thing without colour. So that no idea lacks colour does not stop one
being conceived, unless to conceive is more than to consider. -/
theorem conceiving_apart_needs_more_than_attention :
    ∃ (has attends : Unit → Bool → Prop) (thing : Bool → Prop),
      (∀ i q, has i q) ∧ StandsFor has attends () thing ∧ thing true ∧ ¬ thing false :=
  ⟨fun _ _ => True, fun _ q => q = true, (· = true),
    fun _ _ => trivial, fun q h => by simp [h], rfl, by decide⟩

/-- What closes the gap on Pearce's reading: if an idea stands for a thing only by
being like it in every respect, it stands for just the thing that has what the
idea has. Nothing is left open, and no idea is general by its own nature. -/
theorem likeness_in_every_respect_stands_for_one (has : I → Q → Prop) (i : I) (thing : Q → Prop) :
    StandsFor has (fun _ _ => True) i thing ↔ thing = has i :=
  ⟨fun h => funext fun q => propext (h q trivial), fun h q _ => by rw [h]⟩

/-- Locke read as selective attention, beside Locke read as omission. An idea that
says only that the respects `A` are as in `v`, and leaves the rest out, stands for
just what some particular attended to in `A` stands for exactly when a particular
idea agrees with `v` there. Berkeley grants the attention at Introduction §16. -/
theorem omission_is_attention (has : I → Q → Prop) (A v : Q → Prop) :
    (∃ i, ∀ thing : Q → Prop,
        StandsFor has (fun _ => A) i thing ↔ ∀ q, A q → (thing q ↔ v q)) ↔
      ∃ i, ∀ q, A q → (has i q ↔ v q) :=
  ⟨fun ⟨i, h⟩ => ⟨i, fun q hq => ((h v).2 (fun _ _ => Iff.rfl) q hq).symm⟩,
    fun ⟨i, hi⟩ => ⟨i, fun _ =>
      ⟨fun s q hq => (s q hq).trans (hi q hq), fun f q hq => (f q hq).trans (hi q hq).symm⟩⟩⟩

/-- Where they part: something can be as the omitting idea says though no idea one
has is. Descartes's thousand-sided figure, understood and not imagined. -/
theorem omission_needs_no_particular :
    ∃ (has : Unit → Bool → Prop) (A v : Bool → Prop),
      (∃ thing : Bool → Prop, ∀ q, A q → (thing q ↔ v q)) ∧ ¬ ∃ i, ∀ q, A q → (has i q ↔ v q) :=
  ⟨fun _ _ => False, fun _ => True, fun _ => True, ⟨fun _ => True, fun _ _ => Iff.rfl⟩,
    fun ⟨_, h⟩ => (h true trivial).2 trivial⟩

/-- Introduction §21: whatever a word does by way of a go-between, a rule laid on
the word does too. The go-between may be anything, Berkeley's particular idea
with its attention included, so this alone cannot tell against Locke's. -/
theorem any_go_between_can_be_dropped {W T : Type} (name : W → I) (apply : I → T → Prop) :
    ∃ rule : W → T → Prop, ∀ w t, rule w t ↔ apply (name w) t :=
  ⟨fun w => apply (name w), fun _ _ => Iff.rfl⟩

/-- Introduction §11, §12, §15: one particular idea, attended to in one respect,
stands for every thing that agrees with it there, however they differ in the
rest. Nothing abstract is needed. -/
theorem particular_stands_for_many (has : Unit → Bool → Prop) (yes : has () true) :
    ∃ one another : Bool → Prop, one false ∧ ¬ another false ∧
      StandsFor has (fun _ q => q = true) () one ∧
      StandsFor has (fun _ q => q = true) () another :=
  ⟨fun _ => True, (· = true), trivial, by decide,
    fun q h => by simp [h, yes], fun q h => by simp [h, yes]⟩

/-- Introduction §16. `rules` are what is known of figures in general, each a
list of qualities and one that follows from them. -/
inductive Proves (rules : List Q → Q → Prop) (mentioned : Q → Prop) : Q → Prop
  | given {q} : mentioned q → Proves rules mentioned q
  | step {from_ q} : rules from_ q → (∀ p, p ∈ from_ → Proves rules mentioned p) →
      Proves rules mentioned q

/-- A figure obeys the rules. -/
def Obeys (rules : List Q → Q → Prop) (figure : Q → Prop) : Prop :=
  ∀ from_ q, rules from_ q → (∀ p, p ∈ from_ → figure p) → figure q

/-- Berkeley's answer is right: what is proved from what the proof mentions holds
of every figure with that, whatever else the one in view has. -/
theorem proof_extends {rules : List Q → Q → Prop} {mentioned figure : Q → Prop} {q : Q}
    (h : Proves rules mentioned q) (obeys : Obeys rules figure)
    (has : ∀ p, mentioned p → figure p) : figure q := by
  induction h with
  | given m => exact has _ m
  | step r _ ih => exact obeys _ _ r ih

/-- And only that: what holds of every figure with the mentioned qualities is
proved, provided there may be a figure that has just what is provable and is
otherwise unsettled. That figure is Locke's abstract triangle. -/
theorem all_figures_iff_proved (rules : List Q → Q → Prop) (mentioned : Q → Prop) (q : Q) :
    (∀ figure, Obeys rules figure → (∀ p, mentioned p → figure p) → figure q) ↔
      Proves rules mentioned q :=
  ⟨fun h => h (Proves rules mentioned) (fun _ _ r a => .step r a) (fun _ m => .given m),
    fun h _ obeys has => proof_extends h obeys has⟩

/-- Kinds of angle: the figure is `0`, right-angled `1`, not right-angled `2`, and
`3` is what is to be shown, which follows either way. -/
def cases_ (from_ : List (Fin 4)) (q : Fin 4) : Prop := q = 3 ∧ (from_ = [1] ∨ from_ = [2])

/-- If every particular figure is settled, one way or the other, something is true
of all of them that is not proved by mentioning only that it is a figure. The
particular diagram's method then needs a proof by cases. -/
theorem settled_figures_need_cases :
    (∀ figure : Fin 4 → Prop, Obeys cases_ figure → figure 0 → (figure 1 ∨ figure 2) → figure 3) ∧
      ¬ Proves cases_ (· = 0) 3 := by
  refine ⟨fun figure obeys _ h => ?_, fun p => ?_⟩
  · cases h with
    | inl h => exact obeys [1] 3 ⟨rfl, .inl rfl⟩ (fun p m => by simp at m; exact m ▸ h)
    | inr h => exact obeys [2] 3 ⟨rfl, .inr rfl⟩ (fun p m => by simp at m; exact m ▸ h)
  · have only : ∀ q, Proves cases_ (· = 0) q → q = 0 := by
      intro q h
      induction h with
      | given m => exact m
      | step r _ ih =>
        cases r.2 with
        | inl e => exact absurd (ih 1 (by simp [e])) (by decide)
        | inr e => exact absurd (ih 2 (by simp [e])) (by decide)
    exact absurd (only 3 p) (by decide)

/-- Introduction §10, §13: if every idea that is a triangle is settled, right-angled
or oblique, none is Locke's "neither". -/
theorem no_abstract_image {T : Type} (triangle right_ oblique : T → Prop)
    (settled : ∀ i, triangle i → right_ i ∨ oblique i) :
    ¬ ∃ i, triangle i ∧ ¬ right_ i ∧ ¬ oblique i :=
  fun ⟨i, t, r, o⟩ => (settled i t).elim r o

/-- An idea that only says what it says can leave the angle out, with nothing
inconsistent. So the refutation needs that an idea has the qualities it
represents. -/
theorem indeterminate_idea_needs_no_contradiction :
    ∃ says : Bool → Option Bool, says true = some true ∧ says false = none :=
  ⟨fun b => if b then some true else none, rfl, rfl⟩

/-- Introduction §18: a definition silent on size fits figures of different
sizes, so it fixes no one of them. -/
theorem definition_fits_many :
    ∃ (triangle : Nat → Prop), ∃ a b, a ≠ b ∧ triangle a ∧ triangle b :=
  ⟨fun _ => True, 1, 2, by decide, trivial, trivial⟩

/-- Introduction §19, §20: a word can have an effect and stand for no idea. -/
theorem significance_without_idea :
    ∃ (stands : Bool → Option Unit) (moves : Bool → Prop), moves true ∧ stands true = none :=
  ⟨fun _ => none, fun _ => True, trivial, rfl⟩

/-- Introduction §22: that I have an idea does not by itself show that I know all
that is in it. -/
theorem transparency_needs_a_premise :
    ∃ (in_it noticed : Nat → Prop), (∀ q, noticed q → in_it q) ∧ ∃ q, in_it q ∧ ¬ noticed q :=
  ⟨fun _ => True, (· = 0), fun _ _ => trivial, 1, trivial, by decide⟩

end Berkeley
