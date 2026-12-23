/-
  Stove's deductivist reading of Hume's argument on induction, and Millican's
  objection that a deductivist Hume would not need the long argument.

  Read: Millican, "Hume's Argument Concerning Induction: Structure and Interpretation"
  (PhD, 1996), chapter 5, §5.1 (Stove's two-stage diagram, his suppressed
  premises, and the "hole in one" argument). Stove (1965, 1973) not read:
  second hand through Millican.
-/
namespace Hume.St

/-- Kinds of inference from observed to unobserved, with whether each is
demonstrative (valid from necessary premises) and whether reason engages us to
make it. -/
structure Scheme (I : Type) where
  demonstrative : I → Prop
  reasonable : I → Prop

/-- (a)-(c): the supposition that the premises hold and the conclusion fails is
intelligible, hence possible. Hume's argument from distinct conceivability
(Treatise 1.3.6, Enquiry 4) gives exactly this for inferences from observed to
unobserved: they are not demonstrative. -/
def NotDemonstrative {I : Type} (s : Scheme I) : Prop := ∀ i, ¬ s.demonstrative i

/-- Stove's suppressed premise (l): only demonstrative inferences are reasonable. -/
def Deductivism {I : Type} (s : Scheme I) : Prop := ∀ i, s.reasonable i → s.demonstrative i

/-- The "hole in one": given (a)-(c) and deductivism, no inference from observed
to unobserved is reasonable, at once, without the Uniformity Principle or any
regress. -/
theorem hole_in_one {I : Type} (s : Scheme I) (h : NotDemonstrative s)
    (d : Deductivism s) : ∀ i, ¬ s.reasonable i :=
  fun i hr => h i (d i hr)

/-- Without deductivism the short argument proves nothing about reason: there is
a scheme with every inference non-demonstrative and some reasonable. So the
longer argument (Uniformity Principle, the circle) is needed exactly to the
extent that Hume is not a deductivist. -/
theorem short_argument_needs_deductivism :
    ∃ s : Scheme Nat, NotDemonstrative s ∧ (∃ i, s.reasonable i) :=
  ⟨⟨fun _ => False, fun i => i = 0⟩, fun _ h => h, 0, rfl⟩

/-! ### Stove's probabilistic reading and von Thun's argument

Millican (1996, §5.2) restates it. Two objects `a`, `b`, a predicate `F`; a
world is a pair of Booleans; a prior is a weight on the four worlds. A
probability `P(X|Y)` is compared by cross-multiplying weights, so everything
stays in `Nat`. -/

/-- Weights of the worlds `(Fa, Fb)`. -/
structure Prior where
  tt : Nat   -- Fa and Fb
  tf : Nat   -- Fa, not Fb
  ft : Nat   -- not Fa, Fb
  ff : Nat   -- neither

def Prior.total (w : Prior) : Nat := w.tt + w.tf + w.ft + w.ff
def Prior.fa (w : Prior) : Nat := w.tt + w.tf
def Prior.fb (w : Prior) : Nat := w.tt + w.ft

/-- IPF: `P(Fb | Fa) = P(Fb)`, cross-multiplied: `tt * total = fb * fa`. -/
def IPF (w : Prior) : Prop := w.tt * w.total = w.fb * w.fa

/-- HISS: `P(Fa ∧ Fb | Fa) = P(Fa ∧ Fb)`, cross-multiplied:
`tt * total = tt * fa`. -/
def HISS (w : Prior) : Prop := w.tt * w.total = w.tt * w.fa

/-- Von Thun's argument in Millican's three-step form: HISS makes either the
joint hypothesis impossible (`tt = 0`) or `Fa` certain (`ft = ff = 0`). -/
theorem hiss_absurd (w : Prior) (h : HISS w) : w.tt = 0 ∨ (w.ft = 0 ∧ w.ff = 0) := by
  unfold HISS Prior.total Prior.fa at h
  by_cases h0 : w.tt = 0
  · exact Or.inl h0
  · right
    have h1 : w.tt * (w.tt + w.tf + w.ft + w.ff) = w.tt * (w.tt + w.tf) := h
    have h2 : w.tt * (w.ft + w.ff) = 0 := by
      have : w.tt * (w.tt + w.tf) + w.tt * (w.ft + w.ff) = w.tt * (w.tt + w.tf) := by
        rw [← Nat.mul_add]; rw [← h1]; congr 1; omega
      omega
    have hp : 0 < w.tt := Nat.pos_of_ne_zero h0
    have := (Nat.mul_eq_zero.mp h2).resolve_left (Nat.pos_iff_ne_zero.mp hp)
    omega

/-- A fair prior on the four worlds: independent, equally likely objects. It
satisfies IPF (the past is irrelevant to the future) and refutes HISS. So
HISS is not the content of IPF: it is a further and absurd claim. -/
def fair : Prior := ⟨1, 1, 1, 1⟩

theorem fair_ipf : IPF fair := by
  simp [IPF, fair, Prior.total, Prior.fb, Prior.fa]
theorem fair_not_hiss : ¬ HISS fair := by
  simp [HISS, fair, Prior.total, Prior.fa]

/- Millican's schema S2, instantiated with `O = Fa`, `E` tautologous and `H = Fb`,
gives `P(Fa ∧ Fb | Fa) = P(Fb)`. Since `P(Fa ∧ Fb | Fa) = P(Fb | Fa)`, this is
IPF again, so the sceptical judgement is the one the fair prior satisfies and
HISS is not. -/

end Hume.St
