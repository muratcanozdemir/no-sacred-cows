/-
  "Hume's theorem" on miracles: Sobel's formula against Millican's.

  Read: Millican, "'Hume's Theorem' concerning miracles", Philosophical
  Quarterly 43 (1993), 489-95, in full; and Millican, "Hume, Miracles, and
  Probabilities: Meeting Earman's Challenge" (2003), §§1-7 (to the end of the
  discussion of subtraction), in which Millican gives up the 1993 reading as
  trivial and as false to the text. Sobel (1987, 1991), Earman (1993, 2000, 2002),
  Holder, Price and Gower are cited at second hand through these. Hume's maxim: Enquiry 10.1, para. 13 ("no testimony is
  sufficient to establish a miracle, unless the testimony be of such a kind,
  that its falsehood would be more miraculous, than the fact, which it
  endeavours to establish").

  Four weights on the worlds (A or not, testimony a or not). A probability is
  a ratio of weights, so comparisons are cross-multiplied and stay in `Nat`.
-/
namespace Hume.Te

structure W where
  aA : Nat    -- the event A occurs and testimony a is given
  nA : Nat    -- A does not occur and a is given
  aN : Nat    -- A occurs, no testimony
  nN : Nat    -- neither

/-- P(A) is `aA + aN` over the total; P(a & not-A) is `nA` over the total. -/
def W.pA (w : W) : Nat := w.aA + w.aN
def W.pFalse (w : W) : Nat := w.nA

/-- Millican (M): A is established by the testimony (probable given a) iff
given a it is more probable than not-A. Cross-multiplied over the common
denominator `P(a)`. -/
def Established (w : W) : Prop := w.nA < w.aA

/-- Sobel (S): the necessary condition `P(A) > P(a and not-A)`. -/
def Sobel (w : W) : Prop := w.pFalse < w.pA

instance : DecidablePred Established := fun w => inferInstanceAs (Decidable (w.nA < w.aA))
instance : DecidablePred Sobel := fun w => inferInstanceAs (Decidable (w.pFalse < w.pA))

/-- Sobel's formula follows from Millican's, trivially. -/
theorem established_gives_sobel (w : W) (h : Established w) : Sobel w := by
  unfold Established at h; unfold Sobel W.pFalse W.pA; omega

/-- But Sobel's is only necessary. The lottery tipster: the prediction is
"worthless" evidence, yet `P(A) > P(a and not-A)`. The weights below give a
case in which Sobel's condition holds and A is not established. -/
def tipster : W := ⟨1, 2, 999, 998⟩

theorem tipster_sobel : Sobel tipster := by decide
theorem tipster_not_established : ¬ Established tipster := by decide

/-- Hume's text states necessity *and* sufficiency ("and even in that case there
is a mutual destruction ... the superior only gives us an assurance suitable to
that degree of force"), so Sobel's one-way formula is too weak a rendering. -/
theorem sobel_not_sufficient : ∃ w : W, Sobel w ∧ ¬ Established w := ⟨tipster, tipster_sobel, tipster_not_established⟩

/-- The diagnostic test: 55 in 55 million have the disease; the test is right
99.9% of the time either way. Weights scaled by 1000. -/
def diagnostic : W := ⟨55 * 999, 54999945 * 1, 55 * 1, 54999945 * 999⟩

/-- A positive test leaves the disease improbable: Hume's check says the test's
falsehood (about 1 in 1000) is *less* miraculous than the disease (1 in a
million), so the test does not establish it. -/
theorem diagnostic_not_established : ¬ Established diagnostic := by decide

/-- The check is correct: the false positives outnumber the disease. -/
theorem falsehood_exceeds_event : ¬ Sobel diagnostic := by decide

/-- Fewer than 1 in 1000 positives is a case of the disease (55 in 55055,
cross-multiplied). -/
theorem few_positives_are_cases : 1000 * diagnostic.aA < diagnostic.aA + diagnostic.nA := by decide

/-! ### The "type" reading (Millican 2003)

Hume's phrase is "testimony of such a kind": the kind is the character and
number of the witnesses and the manner of delivery, apart from what is reported.
Take the event's probability `m` and the testimony's probability of falsehood `f`,
independent. Over a common denominator `d`, `m + m' = d` and `f + f' = d`. The
weight of "the event occurs and is reported" is `m * f'` (reported truly) and of
"it does not occur and is reported" is `m' * f`. -/

/-- Under independence, the report is more likely true than false iff `f < m`:
"its falsehood would be more miraculous than the fact". Not a tautology: the two
sides are the probabilities of the testimony's falsehood and of the event, each
taken apart from the other. -/
theorem type_reading (d m m' f f' : Nat) (hd : 0 < d) (hm : m + m' = d) (hf : f + f' = d) :
    m' * f < m * f' ↔ f < m := by
  have h1 : m * f + m * f' = m * d := by rw [← Nat.mul_add, hf]
  have h2 : m * f + m' * f = d * f := by rw [← Nat.add_mul, hm]
  constructor
  · intro h
    by_cases hlt : f < m
    · exact hlt
    · have : m * d ≤ f * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.mul_comm f d] at this
      omega
  · intro h
    have : d * f < d * m := Nat.mul_lt_mul_of_pos_left h hd
    rw [Nat.mul_comm d m] at this
    omega

/-- The medical test, in the type reading: `m = 1/10^6`, `f = 1/10^3`, over the
denominator 10^6. The falsehood of the report is *more* probable than the disease,
so the report does not establish it. -/
theorem medical_type : ¬ (999999 * 1000 < 1 * 999000) := by decide

/-- Where the two are equal, Hume's maxim is silent: the report is not more likely
true than false either. -/
theorem equal_is_not_established (d m m' f f' : Nat) (hd : 0 < d) (hm : m + m' = d)
    (hf : f + f' = d) (h : f = m) : ¬ (m' * f < m * f') := by
  rw [type_reading d m m' f f' hd hm hf]; omega

/- Independence fails for lottery claims (a mistaken positive number is a
falsehood, a mistaken negative is not), so `f` depends on what is reported and the
type reading does not claim to cover them (Millican 2003, §5). Not modelled. -/

/-! ### "Subtracting" probabilities (§7)

Gower's reading: force is positive instances minus negative. It is not invariant
under splitting the cases: 2:1 and 4:2 are the same balance, but subtraction
gives 1 and 2. Hume's own proportional division (Treatise 1.3.11) gives a
credibility `(p - n)/(p + n)` that is invariant. Cross-multiplied. -/

def gower (p n : Nat) : Nat := p - n

theorem gower_not_invariant : gower 2 1 ≠ gower 4 2 := by decide

/-- The proportional credibility is the same for 2:1 and 4:2 (cross-multiplied). -/
theorem credibility_invariant : (2 - 1) * (4 + 2) = (4 - 2) * (2 + 1) := by decide

/-- And 3:1 gives credibility 1/2, that is probability 3/4. -/
theorem three_to_one : (3 - 1) * 2 = (3 + 1) * 1 := by decide

/-- The second half of the maxim as an approximation (Millican 2003, §7). A miracle
of probability 3/1000 reported by testimony whose falsehood has probability 1/1000:
Hume's subtraction gives probability 3/4; the exact posterior is 2997/3994, which
is within 6/(4 * 3994) of it. The two agree more closely the smaller `m` and `f`. -/
theorem subtraction_approximates_bayes :
    3 * 3994 ≤ 4 * 2997 ∧ 4 * 2997 - 3 * 3994 = 6 := by decide

/-! ### The contrary-miracles argument (Enquiry 10.24; Millican 2011, §14)

Hume: miracles of rival religions are "contrary facts", so each destroys the other.
That holds if each miracle's bearing on its religion is demonstrative. If it is only
probabilistic, a Christian miracle raises the probability of supernatural agency and
with it that of an Islamic one. Worlds: naturalism, a supernatural agent who works
both kinds, one who works only Christian, one only Islamic. -/

structure Rel where
  nat : Nat      -- no supernatural agency
  both : Nat     -- agency that works both kinds of miracle
  onlyC : Nat    -- Christian miracles only
  onlyI : Nat    -- Islamic miracles only

/-- `P(I | C) > P(I)`, cross-multiplied: `both * total > (both + onlyI) * (both + onlyC)`. -/
def Rel.total (r : Rel) : Nat := r.nat + r.both + r.onlyC + r.onlyI

def RaisesRival (r : Rel) : Prop :=
  (r.both + r.onlyI) * (r.both + r.onlyC) < r.both * r.total

def sample : Rel := ⟨90, 5, 3, 2⟩

instance : DecidablePred RaisesRival := fun r =>
  inferInstanceAs (Decidable ((r.both + r.onlyI) * (r.both + r.onlyC) < r.both * r.total))

/-- With a naturalist prior and some chance of an agent who works both, a Christian
miracle makes an Islamic one more probable: `5/8` against `7/100`. So the miracles
are not "contrary facts". -/
theorem miracles_need_not_be_contrary : RaisesRival sample := by decide

/-- If no world has an agent working both kinds (the demonstrative case), the Christian
miracle excludes the Islamic one: `P(I | C) = 0`. -/
theorem demonstrative_case_is_contrary (r : Rel) (h : r.both = 0) :
    ¬ RaisesRival r := by
  unfold RaisesRival; rw [h]; simp

/-! ### Where the maxim fails (Millican 2011, §19)

The type reading takes the probability of a *false report of this event* to be the
testimony's error rate `f`. A false report can take many forms. Let a witness with
error rate 1/100 report one of `N` precisely specified events, and an error choose
among them uniformly, so a false report of this particular event has probability
`f / N`. The event has prior `1/D`. With `D = N = 10^6`, over the common
denominator `100 * D * N`: a true positive weighs `99 * N`, a false positive of this
very description weighs `D - 1`. -/

/-- For every prior `1/D` with `D ≥ 100` and every number `N ≥ D` of alternative
descriptions, the type maxim (which compares `f = 1/100` with `m = 1/D`, that is
`D < 100`) rejects the report, although true positives outweigh false positives
of that very description (`D - 1 < 99 * N`). The red lorry counterexample (Campbell,
Price). -/
theorem type_maxim_wrongly_rejects (D N : Nat) (hD : 100 ≤ D) (hN : D ≤ N) :
    ¬ (1 * D < 1 * 100) ∧ (D - 1 < 99 * N) := by
  constructor <;> omega

/-- The revised maxim compares the probability `g` of a false report of *this*
event, here `1/N`-th of the error rate, with `m`: over `100 * D * N`, `g = D` and
`m = 100 * N`, and `D < 100 * N` holds, so it accepts. -/
theorem revised_maxim_accepts (D N : Nat) (hN : D ≤ N) (hD : 0 < D) : D < 100 * N := by
  omega

end Hume.Te
