/-
  Two modalities in Hume, and the two definitions of cause.

  Read: Millican, "Hume on Modality" (2021, ch. 32 of the Routledge Handbook of
  Modality), §§32.1-32.5 (to the discussion of the two definitions in the Enquiry).
  Stroud, Garrett and Locke are cited at second hand through it.
-/
namespace Hume.Mod

/-! ### Conceptual against causal modality

A world is a function from places in a sequence to a Boolean (the event occurs
or not). Conceptual possibility: any world whatever ("whatever we conceive is
possible"). Causal possibility: a world that respects the laws the experience
has taught. -/

abbrev World := Nat → Bool

/-- Conceptual possibility: no constraint but conceivability. -/
def conceptuallyPossible (_ : World) : Prop := True

/-- A law: wherever A occurs (at `n`), B occurs at `n + 1`. -/
def respectsLaw (w : World) : Prop := ∀ n, w (2 * n) = true → w (2 * n + 1) = true

/-- "B follows A" holds in every causally possible world, so it is causally
necessary; but its denial is conceptually possible. This is why only experience
can teach a causal law: nothing conceptual rules the denial out
(T 1.3.15.1: "any thing may produce any thing"). -/
theorem causal_necessity_is_not_conceptual :
    (∀ w, respectsLaw w → w 0 = true → w 1 = true) ∧
    (∃ w, conceptuallyPossible w ∧ w 0 = true ∧ w 1 = false) := by
  refine ⟨fun w h h0 => h 0 (by simpa using h0), ?_⟩
  exact ⟨fun n => decide (n = 0), trivial, by simp, by simp⟩

/-- The "New Hume" reading (Wright, Strawson, Kail): genuine causation has an
underlying power that would let B be inferred from A a priori, that is, B follows A
in every conceptually possible world. With Hume's repeated appeal to conceivability
this is refuted: a conceivable world has A without B (Millican 2021, n. 14). -/
theorem a_priori_power_clashes_with_conceivability :
    ¬ (∀ w : World, conceptuallyPossible w → w 0 = true → w 1 = true) := by
  intro h
  obtain ⟨_, w, hw, h0, h1⟩ := causal_necessity_is_not_conceptual
  have := h w hw h0
  rw [h1] at this; exact Bool.false_ne_true this

/-! ### The two definitions of cause

History of the instances: a list, `true` where A was followed by B. The first
definition is regularity: all instances are followed. The second is the mind's
transition: the mind passes from A to B once it has seen enough instances and those
that it has noticed were followed. The mind notices only the first `k`. -/

def def1 (h : List Bool) : Prop := ∀ b ∈ h, b = true
def def2 (k : Nat) (h : List Bool) : Prop := h.length ≥ k ∧ ∀ b ∈ h.take k, b = true

/-- A regularity with too few instances to produce the mind's transition: the first
definition applies, the second does not. Hume's advice here: look for the genuine
cause so as to extend our inferences. -/
theorem def1_without_def2 : def1 [true] ∧ ¬ def2 3 [true] := by
  refine ⟨by simp [def1], ?_⟩
  intro ⟨h, _⟩; simp at h

/-- The mind passes from A to B though the history has an exception it did not
notice (it only counted the first three): the second applies, the first does not.
Hume's advice here: correct our inferential behaviour (T 1.3.13.7, 11). -/
theorem def2_without_def1 : def2 3 [true, true, true, false] ∧ ¬ def1 [true, true, true, false] := by
  refine ⟨⟨by simp, by simp⟩, ?_⟩
  intro h
  have := h false (by simp)
  simp at this

/-- Where the mind has counted every instance, and found them all followed, the two
coincide: the regularity is then the whole of what it has seen. So the first
definition dominates in that the second can be corrected by it. -/
theorem coincide_when_all_noticed (k : Nat) (h : List Bool) (hk : h.length ≤ k) :
    def2 k h ∧ h.length = k → def1 h := by
  intro ⟨⟨_, h2⟩, hl⟩ b hb
  have : h.take k = h := List.take_of_length_le (by omega)
  exact h2 b (by rw [this]; exact hb)

/-! ### Consequentiality, and the vulgar against the philosopher

Millican (2008, "Hume's Idea of Necessary Connexion: Of What is it the Idea?") reads
Hume's quarry as a generic idea of one thing's being a consequence of another, of
which strict necessity is a top degree. A history of `n` instances with `p`
followed is a degree `(p, n)`; necessity is `p = n`; probability is `0 < p < n`. -/

def Necessary (p n : Nat) : Prop := 0 < n ∧ p = n
def Probable (p n : Nat) : Prop := 0 < p ∧ p < n
/-- A class is uniform if all of it is followed or none of it is. -/
def Uniform (p n : Nat) : Prop := p = 0 ∨ p = n

instance (p n : Nat) : Decidable (Necessary p n) := inferInstanceAs (Decidable (0 < n ∧ p = n))
instance (p n : Nat) : Decidable (Probable p n) := inferInstanceAs (Decidable (0 < p ∧ p < n))
instance (p n : Nat) : Decidable (Uniform p n) := inferInstanceAs (Decidable (p = 0 ∨ p = n))

/-- The same idea covers both and they exclude each other. -/
theorem necessary_not_probable (p n : Nat) : Necessary p n → ¬ Probable p n := by
  intro ⟨_, h⟩ ⟨_, h2⟩; omega

/-- The vulgar read a mixed history as a cause that sometimes fails; the philosopher
finds a hidden factor that separates the instances. Each pair is (hidden factor,
whether the effect followed). Pooled, the history is probable; split by the hidden
factor, each class is uniform ("a contrariety of effects betrays a contrariety of
causes"). -/
def pooled : List (Bool × Bool) := [(true, true), (true, true), (false, false)]

def countFollowed (h : Bool) (l : List (Bool × Bool)) : Nat :=
  (l.filter (fun x => x.1 == h && x.2)).length
def countAll (h : Bool) (l : List (Bool × Bool)) : Nat := (l.filter (fun x => x.1 == h)).length
def totalFollowed (l : List (Bool × Bool)) : Nat := (l.filter (fun x => x.2)).length

theorem pooled_is_probable : Probable (totalFollowed pooled) pooled.length := by decide

theorem each_class_is_uniform :
    Uniform (countFollowed true pooled) (countAll true pooled) ∧
    Uniform (countFollowed false pooled) (countAll false pooled) := by
  decide

/-! ### The counterfactual variant of the first definition

Millican (2021, "Hume on Causation and Causal Powers", n. 12): the Enquiry adds
"or in other words, where, if the first object had not been, the second never had
existed". Over a history of pairs (A occurs, B occurs), that is not equivalent. -/

def firstDef (h : List (Bool × Bool)) : Prop := ∀ x ∈ h, x.1 = true → x.2 = true
def counterfactualDef (h : List (Bool × Bool)) : Prop := ∀ x ∈ h, x.1 = false → x.2 = false

/-- B occurs without A: the first holds (vacuously), the counterfactual fails. -/
theorem first_without_counterfactual :
    firstDef [(false, true)] ∧ ¬ counterfactualDef [(false, true)] := by
  refine ⟨by simp [firstDef], ?_⟩
  intro h
  have := h (false, true) (by simp) rfl
  simp at this

/-- A occurs without B: the counterfactual holds (vacuously), the first fails. This
is the conflation in the fourth rule ("the same cause always produces the same
effect, and the same effect never arises but from the same cause"). -/
theorem counterfactual_without_first :
    counterfactualDef [(true, false)] ∧ ¬ firstDef [(true, false)] := by
  refine ⟨by simp [counterfactualDef], ?_⟩
  intro h
  have := h (true, false) (by simp) rfl
  simp at this

/-! ### Adequacy and the Conceivability Principle (Millican 2007, §3.3)

Kail answers the argument against a priori powers by restricting the Conceivability
Principle to adequate ideas, citing T 29. T 29 says the converse: where ideas are
adequate, what is inconceivable is impossible. The two claims are independent, so
the one adequacy clause Hume states does not restrict the principle he uses. -/

structure Case where
  conceivable : Bool
  possible : Bool
  adequate : Bool

/-- The Conceivability Principle as Hume uses it (T 89, A 650): no restriction. -/
def CP (c : Case) : Prop := c.conceivable = true → c.possible = true

/-- Kail's restricted version. -/
def CPAdequate (c : Case) : Prop :=
  c.adequate = true → c.conceivable = true → c.possible = true

/-- What T 29 says: with adequate ideas, inconceivable is impossible, so possible
is conceivable. -/
def T29 (c : Case) : Prop :=
  c.adequate = true → c.possible = true → c.conceivable = true

/-- T 29 does not give the principle: an inadequate case that is conceivable but
not possible satisfies T 29 and violates CP. -/
theorem t29_does_not_give_cp : ∃ c : Case, T29 c ∧ ¬ CP c :=
  ⟨⟨true, false, false⟩, by simp [T29], by simp [CP]⟩

/-- Nor does the principle give T 29: an adequate case that is possible but
inconceivable satisfies CP and violates T 29. -/
theorem cp_does_not_give_t29 : ∃ c : Case, CP c ∧ ¬ T29 c :=
  ⟨⟨false, true, true⟩, by simp [CP], by simp [T29]⟩

/-- Under Kail's restriction a conceivable A-without-B in inadequate ideas is no
evidence that A-without-B is possible. The argument against a priori powers then
loses its premise, which is why the restriction would rescue them, were it
Hume's. -/
theorem kail_restriction_leaves_room :
    ∃ c : Case, CPAdequate c ∧ c.conceivable = true ∧ c.possible = false :=
  ⟨⟨true, false, false⟩, by simp [CPAdequate], rfl, rfl⟩

/-- The unrestricted principle excludes that: no case is conceivable and not
possible. -/
theorem cp_closes_the_room (c : Case) (h : CP c) :
    ¬ (c.conceivable = true ∧ c.possible = false) := fun ⟨a, b⟩ => by
  have := h a; rw [b] at this; exact Bool.false_ne_true this

end Hume.Mod
