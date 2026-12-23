/-
  Three theses that "the doctrine of necessity" is said to be, and Hume's hidden
  causes (Treatise 1.3.12.5 = Enquiry 8.13).

  Read: Millican, "Hume's Determinism" (2005, Canadian Journal of Philosophy),
  in full. Morris, Harris, Stroud, Garrett, Penelhum and Botterill are cited at
  second hand through it.
-/
namespace Hume.Dt

/-- A causal relation on states of the world: `r p s` says `p` is a cause of `s`
(an earlier state from which `s` follows). -/
def Universal (r : Nat → Nat → Prop) : Prop := ∀ s, ∃ p, r p s
/-- Every state has exactly one outcome: "no indifference, no liberty". -/
def Strict (r : Nat → Nat → Prop) : Prop := ∀ p, ∃ s, r p s ∧ ∀ t, r p t → t = s

/-- Strict determinism without universal causation: the first state is nothing's
effect. So the Causal Maxim is a further claim, which Hume also makes. -/
theorem strict_not_universal : ∃ r : Nat → Nat → Prop, Strict r ∧ ¬ Universal r := by
  refine ⟨fun p s => s = p + 1, ?_, ?_⟩
  · intro p; exact ⟨p + 1, rfl, fun t h => h⟩
  · intro h; obtain ⟨p, hp⟩ := h 0; omega

/-- Universal causation without strict determinism: every state has a cause, but a
state may be followed by either of two. So the Causal Maxim alone does not give
"necessity" in Hume's strong sense, and a probabilistic cause is not excluded by it. -/
theorem universal_not_strict : ∃ r : Nat → Nat → Prop, Universal r ∧ ¬ Strict r := by
  refine ⟨fun _ _ => True, fun s => ⟨0, trivial⟩, ?_⟩
  intro h
  obtain ⟨s, _, hs⟩ := h 0
  have := hs (s + 1) trivial
  omega

/-! ### Hidden causes

Philosophers "observe that, upon an exact scrutiny, a contrariety of effects always
betrays a contrariety of causes". A state is a pair (visible, hidden). The law
below is strict on pairs, but seen through the visible part alone it is not: the
same visible state is followed by different visible states. -/

/-- The fine law: the hidden bit decides, then flips. -/
def fine : Nat × Nat → Nat × Nat → Prop
  | (v, h), (v', h') => v' = v + h ∧ h' = 1 - h

/-- The coarse relation: what the observer who sees only `v` can say. -/
def coarse (v v' : Nat) : Prop := ∃ h h' : Nat, h ≤ 1 ∧ fine (v, h) (v', h')

/-- The fine law is strict (each pair has exactly one outcome). -/
theorem fine_strict : ∀ vh : Nat × Nat, ∃ t, fine vh t ∧ ∀ u, fine vh u → u = t := by
  intro ⟨v, h⟩
  refine ⟨(v + h, 1 - h), ⟨rfl, rfl⟩, ?_⟩
  intro ⟨a, b⟩ ⟨ha, hb⟩; simp_all

/-- The coarse relation is not: from visible state 0, both 0 and 1 can follow. This
is the appearance that the vulgar attribute "to such an uncertainty in the causes". -/
theorem coarse_looks_chancy : coarse 0 0 ∧ coarse 0 1 :=
  ⟨⟨0, 1, by omega, by simp [fine]⟩, ⟨1, 0, by omega, by simp [fine]⟩⟩

/-- So apparent chance is no evidence against a strict law one level down; and
equally, no amount of coarse regularity is evidence for it. This is the empirical
basis Hume gives (the philosophers' experience of finding hidden causes) and also
why it cannot be conclusive. -/
theorem chance_is_compatible_with_strict_law :
    (∀ vh : Nat × Nat, ∃ t, fine vh t ∧ ∀ u, fine vh u → u = t) ∧ coarse 0 0 ∧ coarse 0 1 :=
  ⟨fine_strict, coarse_looks_chancy⟩

/-! ### Clarke and Collins: a verbal dispute about "necessity"

Read: Millican (2010, "Hume's Determinism", Canadian Journal of Philosophy 40),
§§I-IV, with Clarke (1705, 1717) and Collins (1717) cited at second hand through it.
Both accept that a man's acts follow from motives by a law; neither says they
follow by mechanical impulse. Collins calls the first "necessity"; Clarke reserves
the word for the second. -/

structure Facts where
  lawful : Bool      -- actions follow universally from motives and circumstances
  mechanical : Bool  -- they follow as a clock's do, by impulse

/-- Collins's use: necessity is determination. -/
def necessaryCollins (f : Facts) : Prop := f.lawful = true
/-- Clarke's use: necessity is mechanical impulse. -/
def necessaryClarke (f : Facts) : Prop := f.lawful = true ∧ f.mechanical = true

/-- The agreed facts about human action. -/
def agreed : Facts := ⟨true, false⟩

/-- The same facts, opposite verdicts: the dispute over "the Doctrine of Necessity"
is verbal as far as these facts go. -/
theorem clarke_collins_verbal : necessaryCollins agreed ∧ ¬ necessaryClarke agreed := by
  simp [necessaryCollins, necessaryClarke, agreed]

/-- Hume's way through: define necessity by what the idea comes from (constant
conjunction and inference), which is the same for matter and mind, so on the
definition no *kind* of cause is left over for the "moral" one. -/
def humean (f : Facts) : Prop := f.lawful = true

theorem humean_agrees_with_collins (f : Facts) : humean f ↔ necessaryCollins f := Iff.rfl

/-! ### The libertarian and the semantic gap (Millican 2007, §3.7)

Hume answers the advocate of free will by closing the meaning of "necessity": there
is nothing to mean beyond the two definitions. The argument needs that closure to be
semantic. An epistemic reading (we cannot know a thicker necessity, but we can refer
to it) leaves the libertarian room to say that matter has it and minds lack it. -/

inductive Notion | thin | thick
  deriving DecidableEq

/-- Which notions a thing instantiates. Humans and matter alike show constant
conjunction and the inference from it (Hume's premise, A 661). -/
def instantiates (matter : Bool) : Notion → Bool
  | .thin => true
  | .thick => matter

/-- The libertarian's claim: some notion of necessity that matter has and human
action lacks. -/
def Gap (meaningful : Notion → Bool) : Prop :=
  ∃ n, meaningful n = true ∧ instantiates true n = true ∧ instantiates false n = false

/-- Closing meaning to the thin notion (the semantic reading): no gap. -/
theorem semantic_closure_no_gap : ¬ Gap (fun n => n == .thin) := by
  intro ⟨n, h1, _, h3⟩
  cases n <;> simp [instantiates] at h1 h3

/-- If a thick notion can be referred to, even without content (the epistemic
reading), there is a gap and the argument against the libertarian fails. -/
theorem epistemic_reading_leaves_gap : Gap (fun _ => true) :=
  ⟨.thick, rfl, rfl, rfl⟩

end Hume.Dt
