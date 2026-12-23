import Paley.Basic

/-! # Natural Theology, chapter V: the replies to the atheistic answers

Source: Paley, *Natural Theology* (1802), chapters IV and V in the archive.org
scan, read in full; OCR errors corrected by hand where quoted.

Chapter V takes four answers in turn. (III) "whatever was there must have had
some form"; (IV) the present forms are what remains of all possible ones, the
rest "being, by the defect of their constitution, incapable of preservation";
(V) "the parts were not intended for the use, but the use arose out of the
parts"; (VI) "a principle of order". It also makes two points about the weight of
evidence: (I) "imperfection, inaccuracy ... may subsist in a considerable degree
without inducing any doubt" about the existence of a creator, though not about
his skill; (VII) "the uncertainty of one thing does not necessarily affect the
certainty of another thing". -/

namespace Paley

/-! ### IV: what a filter on viability leaves

Paley: if every possible variety had been tried and only those died that could
not live and propagate, then forms that can live and propagate but serve the
animal no better would be as common as the rest. Take counts: `a` adapted forms,
`u` viable but unadapted ones; the unviable ones are removed, and the survivors
are `a + u`. -/

/-- The share of adapted forms among survivors of a viability filter is at most
one half, whenever viable unadapted forms are at least as many as adapted ones
(Paley: "we may modify any one species many different ways, all consistent with
life"). -/
theorem viability_filter_leaves_unadapted (a u : Nat) (h : a ≤ u) : 2 * a ≤ a + u := by
  omega

/-- By contrast, where adapted forms leave more descendants than the unadapted
(a factor of two, say), the ratio of unadapted to adapted falls below any bound
after enough generations: Paley's target is the filter, not this. -/
theorem differential_reproduction_enriches (a u k : Nat) (ha : 0 < a) :
    ∃ t, k * u < a * 2 ^ t := by
  refine ⟨k * u, ?_⟩
  have h1 : k * u < 2 ^ (k * u) := Nat.lt_two_pow_self
  have h2 : 2 ^ (k * u) ≤ a * 2 ^ (k * u) := Nat.le_mul_of_pos_left _ ha
  omega

/-! ### I and VII: when ignorance or defect leave an inference where it was

Likelihoods of two independent parts of the evidence under design and under
chance, in the manner of `FavoursDesign`: a part is neutral when the two
likelihoods are equal. -/

/-- If the part we cannot explain is equally likely on both hypotheses, it makes
no difference to which the known part favours. -/
theorem neutral_part_changes_nothing (ld1 lc1 n : Nat) (hn : 0 < n) :
    FavoursDesign ld1 lc1 ↔ FavoursDesign (ld1 * n) (lc1 * n) := by
  unfold FavoursDesign
  exact (Nat.mul_lt_mul_right hn).symm

/-- The premise is that it is neutral. A defect that is much likelier on chance
than on design can reverse a verdict that the known part gives. -/
theorem defect_needs_neutrality :
    FavoursDesign 90 10 ∧ ¬ FavoursDesign (90 * 1) (10 * 20) := by
  simp [FavoursDesign]

end Paley
