# Literature survey (18 December 2026)

Done after the first formalisation, not before. Not systematic: a few web
searches and the sources below.

## How much was read

| Source | Read |
|---|---|
| J. Morrison, "The Relation Between Conception and Causation in Spinoza's Metaphysics", *Philosophers' Imprint* 13:3 (2013) | pp. 1-15; later pages not read |
| Y. Nakamura, "Bennett's Conjecture in Lean 4", [arXiv:2605.02331](https://arxiv.org/abs/2605.02331), and [code](https://github.com/Nakammura/spinoza-ethica-lean) | abstract, repository README, part of the paper; the rest by summary; code not read |
| [IEP, "Spinoza: Metaphysics"](https://iep.utm.edu/spinoz-m/) | about the first two thirds |
| [SEP, S. Newlands, "Spinoza's Modal Metaphysics"](https://plato.stanford.edu/entries/spinoza-modal/) | first part; the rest by summary |
| [M. Della Rocca, review of D. Garrett, *Nature and Necessity in Spinoza's Philosophy*](https://ndpr.nd.edu/reviews/nature-and-necessity-in-spinozas-philosophy-oxford-university-press/) | all |
| [SEP, "Computational Philosophy"](https://plato.stanford.edu/entries/computational-philosophy/) | summary of the Spinoza passage |

| P. Sierra Márquez, [*A formalization of Spinoza's Ethics, Part 1*](https://eprints.illc.uva.nl/id/document/9479), MSc thesis, Amsterdam (2017) | introduction, pp. 47-56 and 61-67 |
| D. Garrett, "Spinoza's Necessitarianism" (course copy of the 2018 reprint) | pp. 98-110 |
| [Spinoza, correspondence](https://www.earlymoderntexts.com/assets/pdfs/spinoza1661part4.pdf), Early Modern Texts version (abridged) | Letters 63-66, 79-84 |

**Still not read:** Della Rocca, "Spinoza's Substance Monism" (2002); Garrett,
"Ethics Ip5" (1990); Curley (1969, 1988); Bennett (1984); Jarrett (1978);
Horner, *Open Philosophy* 2 (2019); Janowicz et al. (2017); an *Ergo* article on
1a4. Sites refused automated access, or no authorised open copy turned up.

## Earlier formalisations

- Nakamura (2026), Lean 4: Part I, with countermodels for P5 and for a premise
  of P14.
- Horner (2019), Prover9 and Mace4: an ontological argument in the *Ethics*
  (second hand).
- Janowicz et al. (2017), Prover9: first eleven propositions (search summary).
- Jarrett (1978): logical reconstruction of Part I (second hand).
- Sierra Márquez (2017): a dependence-graph language for P1-P23. It takes A4 as
  a biconditional. Its models are required to contain exactly one substance
  (p. 55), so monism there is built into the semantics rather than derived.

## What was already known

| Result here | Prior work |
|---|---|
| P5 fails for substances that share one attribute | Leibniz; Bennett; machine-checked in Lean 4 by Nakamura |
| God against a one-attribute rival (`plenitude_refutes_p5`) | the problem Garrett and Della Rocca discuss (review) |
| A4 and its converse (`p25_needs_converse`) | long debated; see below |
| Finite modes against P16, P21, P28 | the standard "finite modes" problem; Curley and Garrett disagree (SEP) |

We have not found the empty-world, indivisibility or "equivalent to the
conclusion" results in what we read. That is not evidence that they are new.

## A4: the positions

Morrison reports that Bennett, Della Rocca, Garrett, Jarrett, Lin, Melamed,
Newlands and Wilson take A4 or Spinoza to hold that conception implies
causation, and argues against them:

- The wording says dependence, not dependence *only*.
- Spinoza never states the converse.
- P25 can be reconstructed without it, using instead that what something inside
  God causes, God causes.
- P7 of Part II needs only "things to ideas"; with P6 corollary it can give the
  other direction.

In Lean: the reconstruction is valid (`p25_morrison`). Given P15 and that
everything has a cause, its new premise is equivalent to "God causes
everything" (`d3_iff_god_causes_all`). Morrison notes separately that Spinoza
already has that conclusion by P16, and asks why P25 is not one step.

One footnote (39) compares the last point to an order-preserving bijection
having an order-preserving inverse. That holds if preserving the order includes
preserving *absence* of relations, as the main text suggests. For partial orders
in the usual sense it fails: `axiom4_not_enough` has a bijection from things to
ideas and no converse.

## Leads not followed

- Della Rocca's and Garrett's replies to Leibniz turn on different halves of D3
  (search summary). Neither is formalised here as its author states it.
- Curley: infinite modes as laws, finite modes only partly determined. Garrett:
  each finite mode follows from God given the whole series.

## Spinoza was asked

- **Letters 63-64 (1675), on A5.** Tschirnhaus, through Schuller, argued that
  God's intellect differs from ours in essence and existence, so has nothing in
  common with it, so by P3 cannot cause it. Spinoza answered that effects
  generally differ from their causes in essence and existence. So that
  difference is not what "nothing in common" means. The abridged reply does not
  say what cause and effect do share.
- **Letters 82-83 (1676), on P16.** Tschirnhaus argued that a definition alone
  yields only one property. Spinoza answered that this holds for beings of
  reason, not real beings: from God's definition he infers necessary existence,
  uniqueness, immutability, infinity. Those are properties of God. The reply
  does not show how modes are inferred. On extension, he says matter must be
  defined by an attribute that "expresses eternal and infinite essence".

## Garrett on necessity

Only the series of finite modes with the greatest perfection is possible. In
Lean this gives P33 if exactly one series is maximal (`p33_garrett`), and not if
two tie (`maximality_needs_uniqueness`). Garrett also argues that Spinoza's
"follows from" is not classical entailment, and suggests the whole series may
itself be an infinite mode.
