# Literature survey (18 December 2026)

Done after the first formalisation, not before. Not systematic: a few web
searches and the sources below.

## Text

The *Ethics* is read in R. H. M. Elwes's English translation (Project Gutenberg 3800),
and quoted as translated.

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

## Second survey: P16 and the twelve propositions left (19 December 2026)

Done before the Lean in `Infinity.lean`, `Essence.lean` and `Effects.lean`.

| Source | Read |
|---|---|
| Elwes translation, Project Gutenberg 3800 | D1-D8, A1-A7, P9, P10, P16, P17, P19-P27, P30, P31, P34-P36 with demonstrations; P28 in part |
| Nakamura's repository: `Definitions.lean`, `Axioms.lean`, `Propositions.lean`, `coverage.md` | in full, through a fetching tool |
| Sierra Márquez (2017) | further passages on 1P15, P16, P19-P23, P28 |
| SEP, "Spinoza's Modal Metaphysics", "Spinoza's Theory of Attributes", "Spinoza" | about the first 40,000 characters of each |
| [Exponent Labs, counter-models for Nakamura's formalisation](https://lean-countermodel-vampire-spinoza.netlify.app/) | all, through a fetching tool |
| Melamed, "The Building Blocks of Spinoza's Metaphysics"; Lin, "Spinoza on Powers and Abilities" | **not read** (access refused) |

### P16

- The demonstration: an intellect infers several properties from a definition,
  more of them the more reality it expresses; God's essence has infinitely many
  attributes; so infinitely many things follow, "that is, all things which can
  fall within the sphere of infinite intellect".
- SEP (modal metaphysics) reads the last clause as ontological plenitude.
- Sierra Márquez states P16 as: there is a mode that depends on God and is
  infinite. That is much weaker than the text.
- A numerosity reading and a totality reading of "infinite" are distinguished in
  a UNC dissertation (search summary only).
- Melamed reads the modes here as God's *propria* (search summary only).
- Tschirnhaus's objection and Spinoza's reply: Letters 82-83, above.
- Nakamura does not state P16. We found no earlier formalisation that separates
  "infinitely many" from "all". The search was short.

### The other twelve

- Nakamura defers P19-P27, P30, P31, P34 and P35, marks P9 as needing a measure
  of reality, and gets P10 in one step from an added axiom.
- Sierra Márquez covers P19-P23 in a dependence-graph language and stops there.
- A description-logic paper covers P1-P15 (search summary only).
- SEP (modal metaphysics) says P9 is claimed "without any explicit argument".
- Lamy (1696) attacks P10: conceptually independent attributes would make
  distinct substances (search summary only). The note to P10 answers the worry.
- P33's note 1 separates necessity from a thing's essence and necessity from its
  cause. P24 needs that distinction.

## Third survey: Part II, P1-P13 (19 December 2026)

Done before the Lean in `Mind.lean`.

| Source | Read |
|---|---|
| Elwes translation | II, definitions, axioms, P1-P13 with demonstrations and notes, the postulates |
| [SEP, "Spinoza's Epistemology and Philosophy of Mind"](https://plato.stanford.edu/entries/spinoza-epistemology-mind/) | about five sixths, through a fetching tool |
| [SEP, N. Shein, "Spinoza's Theory of Attributes"](https://plato.stanford.edu/entries/spinoza-attributes/) | all, through a fetching tool |
| K. Hübner, [chapter on the parallelism doctrine](https://phil971-2022.colinmclear.net/materials/readings/hubner-parallelism.pdf) | pp. 146-159 |
| [skbaek/Ethics, `Ethics.v`](https://github.com/skbaek/Ethics/blob/master/Ethics.v) (Coq) | outline of declarations only: it reaches Part I, P11, with added axioms; no Part II in this file |
| R. Noorloos, thesis on mind-body parallelism | **not read** (no PDF served) |

### Readings

- **II, P7.** Sometimes read as one doctrine of isomorphism (Melamed). Others
  separate a parallelism of representation from one of identity (Deleuze, Della
  Rocca, Donagan, Nadler, as listed by Hübner). Hübner argues the relations are
  identity and unity and avoids the word "parallelism".
- **Axiom 4**, on which P7 rests: Bennett and Gueroult restrict it to adequate
  knowledge; Wilson rejects the restriction.
- **Mind and body.** Della Rocca treats "is extended" and "is thinking" as
  referentially opaque; Bennett reads the identity as one of properties (SEP).
- **Thought and the other attributes.** Curley and Melamed hold that Thought is
  special, so P7 is not a biconditional (SEP). Tschirnhaus raised the problem
  (Letters 65-66).
- **Every thing has a mind** (note to P13): Wilson presses the objection that
  our mind would be another subject's idea (SEP).

### What was already known

- That ideas of the modes of all attributes make Thought larger than the others
  is Tschirnhaus's problem and widely discussed. `thought_exceeds` is a small
  version of it.
- The formalisations we found (Nakamura; Sierra Márquez; skbaek's Coq file) do
  not treat Part II. A Prover9 study may treat some of it (search summary only).
  The search was short.

## Fourth survey: Part II, P14-P31 (19 December 2026)

Done before the Lean in `Knowledge.lean`.

| Source | Read |
|---|---|
| Elwes translation | II, P14-P31 with demonstrations, corollaries and notes |
| SEP, "Spinoza's Epistemology and Philosophy of Mind" | as above |
| Della Rocca and Bennett on adequacy; K. Hübner on representation and identity | **search summaries only** |

- **Adequacy.** A common reading: an idea is adequate in a mind when its causes
  are inside that mind. Della Rocca (2001) is reported to argue that the
  infinite regress of causes then puts adequate ideas of particular things out
  of a finite mind's reach. `no_adequate` is that argument, so it is not new.
- **Ideas of ideas.** The note to P21 says the idea of an idea is the idea
  itself considered without its object. Read so, there is no regress.
- **P13 again.** A further search found nothing stating the part-and-whole
  difficulty of `p13_needs_one_subject`. Garrett on individuation was not found
  or read, so this is no evidence that it is new.

## Fifth survey: Part II, P32-P49 (19 December 2026)

Done before the Lean in `Reason.lean`.

| Source | Read |
|---|---|
| Elwes translation | II, P32-P49 with demonstrations; long notes in part |
| SEP, "Spinoza's Epistemology and Philosophy of Mind" | as above |
| Commentary on P38, P43, P49 | **search summary only** |

- **Common notions.** LeBuffe, G. Marshall and J. Steinberg are reported (SEP)
  to hold that adequate ideas are innate. `p38_not_from_particulars` pushes the
  same way, given the causal reading of adequacy.
- **P43.** Readers disagree on whether certainty comes with the true idea itself
  or with a further idea of it (search summary).
- **P48, P49.** Usually read as rejecting Descartes's separate faculty of will.
- We found no earlier formalisation of these. The search was short.

## Sixth survey: Part III, P1-P13 (19 December 2026)

Done before the Lean in `Affects.lean`.

| Source | Read |
|---|---|
| Elwes translation | III, preface, definitions, postulates, P1-P13 with demonstrations and notes |
| [SEP, "Spinoza's Psychological Theory"](https://plato.stanford.edu/entries/spinoza-psychological/) (revised 2024) | sections 1.1-1.3 and most of 2.1-2.2, through a fetching tool |
| J. Bennett, ["Teleology and Spinoza's Conatus"](https://www.earlymoderntexts.com/assets/jfb/telcon.pdf), *Midwest Studies in Philosophy* 8 (1983) | §§8-12 and a little of the earlier part |
| Della Rocca, Garrett, Viljanen, Lin on the conatus argument | **search summaries only** |

**Not read** (access refused or no authorised open copy found): Garrett,
"Spinoza's *Conatus* Argument" (2002); Della Rocca (1996, 2008); Lin (2004);
Viljanen's chapter.

### Readings

- **P4.** Bennett: faulty, because it runs together what a thing's nature makes
  logically necessary and what its state at one time causes later. SEP: not
  clearly self-evident; apparent self-destroyers such as a lit candle would have
  to be denied to be genuine things. Garrett is reported (SEP) to treat at
  least some apparent self-destruction, such as suicide (IV, P20, note), as
  destruction by external causes.
- **P4 to P6.** Bennett: a sequence of invalidities, ending in a slide from "if
  y does it, it does not harm y" to "if it would help y, y does it". SEP: not
  striving to destroy oneself is not yet striving to persevere. Garrett is
  reported (review, search summary) to defend the argument using a notion of
  inherence.
- **The repair by inertia.** A thing strives to do F if it does F unless
  external causes prevent it (Della Rocca, search summary; SEP cites Curley for
  something similar). SEP says this fits ill with Spinoza's account of human
  motivation.
- **P12, P13.** Bennett: openly teleological, against the Appendix to Part I.
  Viljanen is reported (search summary) to raise them against the inertial
  reading. SEP reports Garrett and Lin as denying that Spinoza rejects all
  teleology, and Carriero as arguing that he does.

### What was already known

- `p6_not_from_p4` is Bennett's objection, and SEP's. `candle_affirms_and_ends`
  is the standard candle case with Bennett's temporal diagnosis.
  `p12_needs_more` is close to Viljanen's problem as summarised.
- We found no machine-checked formalisation of Part III. A search summary
  mentions an informal formal reconstruction in *Cosmos and History*. The search
  was short.

## Seventh survey: Part III, P14 on, and Parts IV and V (19 December 2026)

Done before the Lean in `Emotions.lean`, `Bondage.lean` and `Freedom.lean`. It
is the thinnest of the surveys relative to the ground covered.

| Source | Read |
|---|---|
| Elwes translation | III, P14-P59 with demonstrations, the definitions of the affects; IV, definitions, axiom, P1-P73; V, preface, axioms, P1-P42 |
| J. Bennett, "Teleology and Spinoza's Conatus" | as above |
| SEP, "Spinoza's Epistemology and Philosophy of Mind" (revised 2026) | up to about two fifths; the section on eternity **by summary only** |
| SEP, "Spinoza" | up to about two fifths; Parts IV and V **by summary only** |
| SEP, "Spinoza's Moral Philosophy"; IEP, "Spinoza: Ethics" | **not read** (no page at the address tried) |
| Commentary on III, P17 and P27; IV, P67-P73; V, P23 | **search summaries only** |

### Readings

- **III, P27.** Imitation of the affects is treated as basic to Spinoza's account
  of social life; Della Rocca, Moreau and Steinberg are cited on it (search
  summary).
- **IV, the free man.** Often said to be an ideal no one can reach; Nadler,
  Kisner and others discuss it (search summary).
- **V, P23.** One paper separates readings on which the mind's eternity is a way
  of knowing that lasts no longer than the body from readings on which the mind
  is literally eternal (Parchment, search summary). Bennett dismisses the
  doctrine and Nadler denies it is personal immortality (SEP, by summary).

### What was already known

We did not check the particular points found in Parts III to V against the
literature, apart from those above. Treat none of them as new. Several are
obvious places to press (III, P40 and P47; IV, P72; V, P35 against P17) and are
likely to have been discussed. We found no earlier formalisation of Parts III,
IV or V; the search was short.

## Eighth survey: checking the findings (19 December 2026)

Done **after** the Lean, to test what the accounts claimed. Several claims did
not survive, partly on the literature and partly on re-reading Spinoza.

| Source | Read |
|---|---|
| Elwes translation | the demonstrations and notes behind each claim below, again |
| J. Harmat, ["Fluctuatio animi"](https://parrhesiajournal.org/wp-content/uploads/2024/08/6.-Jonathan-Harmat-Fluctuatio-Animi-On-the-Role-of-%E2%80%98Vacillation-of-Mind-in-Spinozas-Ethics.pdf), *Parrhesia* 39 (2024) | passages on P17 and contrariety |
| L. Shapiro, ["Spinoza on the Association of Affects"](https://lisacshapiro.org/wp-content/uploads/2012/04/shapirospinozaassociationaffects-fin.pdf) | passages on P17 |
| I. MacLean-Evans, ["External Conditions, Internal Rationality"](https://jss.rug.nl/article/download/38201/36935/53166) (on suicide) | passages on suicide, lying and Bennett |
| J. Grey, [review of Nadler, *Think Least of Death*](https://greyjohn.msu.domains/wp-content/uploads/2023/08/Grey-on-Nadler-2020-Spinoza.pdf) | all |
| O. Koistinen, ["Bennett on Spinoza's Philosophical Psychotherapy"](https://www.bu.edu/wcp/Papers/Mode/ModeKois.htm) | all, through a fetching tool |
| [IEP, "Spinoza: Moral Philosophy"](https://iep.utm.edu/spin-mor/) | about the first two thirds |
| [A. Pruss, "Spinoza and Kant on reason and universalizability"](http://alexanderpruss.blogspot.com/2011/12/spinoza-and-kant-on-reason-and.html) (blog) | the post |
| Melamed on V, P35; Bennett and Della Rocca on III, P27; Koistinen ed., *Cambridge Companion*, on IV, P18 and V, P6 | **search summaries only** |

**Not read** (refused or not found): Garrett, "A Free Man Always Acts Honestly,
Not Deceptively"; Bennett, *A Study of Spinoza's Ethics*; Della Rocca on the
imitation of affects.

### Claims withdrawn or narrowed

| Claim made | What is the case |
|---|---|
| III, P40 needs a further premise to turn hatred back on the other | The demonstration states it: by hypothesis I conceive no other cause of the pain (`E3.p40_by_hypothesis`) |
| III, P47 covers only things like us | True of the first demonstration only. The note gives a second that does not use likeness |
| IV, P18 cannot hold with III, P37 | Only if P37 makes joy and pain yield equal desires. It says each desire grows with its affect, which is compatible (`E4.p18_with_monotone_p37`) |
| III, P28 needs a step from imagining to acting | The demonstration supplies it from the equality of mind's and body's endeavour |
| IV, P4: the axiom only says something *can* destroy him | Spinoza does not argue from the axiom alone; see the tenth survey |
| IV, P31 needs that agreement is not indifferent | The demonstration argues this from III, P6 |
| V, P4 gives a conception of something in a state, not of it | Spinoza's note says as much: "if not absolutely, at any rate in part" |
| III, P17 clashes with P5 | Answered by the note (different parts of the body) and IV, D5; Shapiro reads it through parts |

### Claims that are not new

| Claim | Precedent |
|---|---|
| III, P4 and P6 gaps | Bennett; SEP. Barbone and Rice answer Bennett on suicide (MacLean-Evans) |
| III, P12: persisting is not gaining power | close to Viljanen (summary) |
| III, P27 assumes representing is having | Bennett, as summarised: confuses representation with imitation |
| IV, P35 needs a good that is not competed for | Spinoza's note to P34 and P36; IEP cites Della Rocca 2004, Kisner 2009, Grey 2013 |
| IV, P72 and self-preservation | A known difficulty (IEP, citing Garrett 1990). Garrett's solution and Nadler's rejection of it: Grey's review |
| V, P35 against P17 | Melamed is reported to call it an apparent flat contradiction (summary) |

On IV, P72, Pruss also holds that the step fails for a narrower rule, but that
the narrower rule defeats itself another way, since the lies would stop being
believed. `E4.p72_narrow_rule` does not address that.

### Claims with no precedent found

This is weak evidence: the searches were short and the main commentaries were not
read.

- IV, P3: a stronger thing for every thing does not give "infinitely
  surpassed".
- V, P33: I, A3 alone does not pass eternity from cause to effect. I, P21-P22
  may supply what is needed.
- V, P6 and IV, P11. Not a clash: V, P5 uses IV, P11 and compares only with
  conceiving simply.
- III, P3: a joint effect of adequate and inadequate ideas. Not searched.

## Re-reading the notes (19 December 2026)

No new secondary literature. Spinoza's notes, in the Elwes translation, against
claims still standing after the eighth survey.

| Claim | What the note does |
|---|---|
| III, P11: parallel causes do not give parallel power | Withdrawn as a gap in Spinoza: II, P13, note states that the mind's powers are in proportion to the body's |
| II, P10: A1 clashes with I, P33 | The note gives a second proof, from I, P5, that does not use A1 |
| I, P9: D4 does not link reality to attributes | The note to I, P10 states the link |
| I, P10: identifying an attribute with its substance allows one each | The note to P10 rejects that identification itself |

The notes read were those to I, P8 and P10, and II, P10 and P13, in addition to
those listed in the eighth survey. Other notes have not been re-read against the
claims.

## Replacing assumed conclusions (19 December 2026)

No new literature: the theorems were rebuilt from the demonstrations in the
Elwes translation. The audit of the previous round missed universally quantified
restatements. It reported 3 theorems whose conclusion was a hypothesis; there
were 32. All were rewritten with the steps their demonstrations cite.

`E4.p58` takes a premise the demonstration does not cite: the agent believes
the praise is given. See the next survey.

## Ninth survey: IV, P58 (19 December 2026)

| Source | What was read |
|---|---|
| Elwes translation | III, P30 and note, P53; definitions of the affects 25, 26, 30; IV, P37 with note 1, P52 with note, P58 with note; V, P36 with note |
| C. Carlisle, "Spinoza's Acquiescentia", *Journal of the History of Philosophy* 55:2 (2017), 209-236, accepted manuscript from [King's Research Portal](https://kclpure.kcl.ac.uk/ws/files/52353233/SPINOZA_S_ACQUIESCENTIA_JHP_revised_version.pdf) | the passages on praise, *gloria* and V, P36; the rest only searched by keyword |
| N. Naaman-Zauderer, on *acquiescentia* and power, [*Journal of Modern Philosophy*](https://jmphil.org/article/id/1917/) (2024) | **not read** (the site refused automated access); a search summary of the abstract only |
| D. Rutherford, "Salvation as a State of Mind" (1999) | **not read**; cited at second hand |

- **Already known:** *gloria* and self-approval are closely tied (V, P36 note;
  Carlisle, who stresses how self-approval depends on others' praise).
- **No finding.** P58 claims that honour *can* arise from reason. A reasonable
  agent praised by reasonable others, and aware of it, is enough, and nothing
  read rules that out. `E4.p58_needs_belief` shows only that the two cited texts
  do not by themselves make honour occur, which the proposition does not claim.
  It was briefly listed as a result and has been removed.

## Tenth survey: IV, P4 (19 December 2026)

| Source | What was read |
|---|---|
| Elwes translation | IV, axiom, P3, P4 with demonstration and corollary; I, P16, P21 (opening), P36 |
| J. Bennett, ["Glimpses of Spinoza"](https://www.earlymoderntexts.com/assets/jfb/glimpses.html), *Syracuse Scholar* 4 (1983) | read through a fetching tool: **does not discuss IV, P4** |
| J. Bennett, *A Study of Spinoza's Ethics* (1984) | **not read**; its objection to P4 as recorded in the earlier survey |
| Searches for commentary on the demonstration | **search summaries only**; none found discussing the use of I, P21 |

- **Readings.** Bennett (second hand): the demonstration runs together what a
  nature makes logically necessary with what a state causes later. That is not
  the difficulty recorded here.
- **No precedent found** for the objection that I, P21 does not apply to what
  follows from God as affected by a particular idea. This is weak evidence: the
  searches were short, and neither Bennett's book nor a commentary on Part IV was
  read. Spinoza's own I, P28 draws the distinction the objection uses.

## Eleventh survey: premises and repairs (19 December 2026)

Sources for the premises added where a demonstration needs one, and for the
charitable readings of propositions that fail as written. Only the passages named
were located, by keyword; none of these works was read through.

| Source | Passage read | Used for |
|---|---|---|
| Spinoza, *On the Improvement of the Understanding*, Elwes ([Gutenberg 1016](https://www.gutenberg.org/ebooks/1016)) | sections 34-35, 92 | idea of an idea; knowing effects through causes |
| Descartes, Second Replies, geometrical exposition, [J. Bennett's version](https://www.earlymoderntexts.com/assets/pdfs/descartes1642_1.pdf) | axioms 1-10 | causes of everything; what a cause contains |
| Descartes, *Principles*, Bennett's version, [Part 1](https://www.earlymoderntexts.com/assets/pdfs/descartes1644part1.pdf) and [Part 2](https://www.earlymoderntexts.com/assets/pdfs/descartes1644part2.pdf) | I.26-27, I.53, I.60-62 (in part), II.37, II.41 | indefinite; principal attribute; distinctions; persistence |
| Hobbes, *Leviathan* ([Gutenberg 3207](https://www.gutenberg.org/ebooks/3207)) | introduction; chapter 2 | likeness of passions; inertia; decaying sense |
| Aristotle, *Posterior Analytics*, tr. Mure ([MIT](http://classics.mit.edu/Aristotle/posterior.mb.txt)) | I.3 | infinite regress |
| Spinoza, Letter 12, [Bennett's version](https://www.earlymoderntexts.com/assets/pdfs/spinoza1661.pdf) | the kinds of infinite | IV, P3 |

Bennett's versions are paraphrasing translations, not literal ones.

**Not read:** Maimonides, Crescas, the scholastic manuals Spinoza knew (Suarez,
Burgersdijk, Heereboord), and Spinoza's *Principles of Descartes's Philosophy*.
Several premises marked "none found" may have sources there.

**Not searched:** whether any of the repairs is already in the commentary. In
particular the joint-power reading of IV, P3 (`E4.p3_joint`) and the use of
IV, P36 for P35 (`E4.p35_by_p36`; Spinoza's own note to P34 and P36 points this
way).

## Twelfth survey: primary sources (19 December 2026)

Passages found by keyword and read in place; no work was read through. These
replace or add to the sources of the eleventh survey.

| Text read | Passage | Bears on |
|---|---|---|
| Spinoza, [*Principles of Descartes' Philosophy*](https://archive.org/details/principlesofdesc00spin), tr. Britan 1905 (scanned text) | I, axiom 11; II, P14 and corollary | causes of everything; III, P4 |
| Spinoza, [*Short Treatise*](https://archive.org/details/spinozasshorttre00spinuoft), tr. Wolf 1910 (scanned text) | I.2 (no two like substances); I.9 (*natura naturata*) | I, P5; I, P31 |
| Descartes, [*Principia*, Latin](https://la.wikisource.org/wiki/Principia_philosophiae) | I.26, I.39, I.49-50, I.53, II.37 | finite mind; common notions; attributes; III, P6 |
| Descartes, *Passions of the Soul*, [J. Bennett's version](https://www.earlymoderntexts.com/assets/pdfs/descartes1649.pdf) | art. 19; the passage on intellectual joy | V, P3; V, P35 |
| Aquinas, *Summa theologiae*, English Dominican translation ([New Advent](https://www.newadvent.org/summa/)) | I q.14 a.4; II-II q.64 a.5; II-II q.110 a.3 | I, P31; III, P6; IV, P72 |
| Aristotle ([MIT](http://classics.mit.edu/)) | *Metaphysics* II.2, VII.10, XII.9; *Rhetoric* II.8; *Ethics* IX.8 | regress; parts; divine thought; pity; common good |
| Hobbes, *Leviathan* | chapters 6 and 11 | III, P12 |
| Diogenes Laertius VII.85-86, tr. Hicks ([Wikisource](https://en.wikisource.org/wiki/Lives_of_the_Eminent_Philosophers/Book_VII)) | the Stoic first impulse | III, P6, P12 |

**Also for IV, P35-P36:** Aristotle, *Ethics* IX.8, holds that if all strove for
what is noble everyone would get the greatest goods, and contrasts these with
"the goods that are objects of competition". That is the distinction
`E4.p35_by_p36` uses.

**Looked for and not obtained:** Crescas (Wolfson's edition is not openly
downloadable); Maimonides, *Guide*, tr. Friedlander (scans searched, the
relevant propositions not located); the scholastic manuals of Suarez,
Burgersdijk and Heereboord; Descartes's French and the Latin of the Second
Replies. The Short Treatise argument for I, P5 is surely discussed in the
commentary, which was not searched.

## Thirteenth survey: the deeper run (23 December 2026)

Done before the Lean in `Eternity.lean` and `Individuation.lean`, and the
addition to `Necessity.lean`. The Latin was read against the English the earlier
models were built from.

| Source | Read |
|---|---|
| Y. Nakamura, [arXiv:2605.02331](https://arxiv.org/abs/2605.02331) (v2, 19 May 2026) | **in full** (10 pages); its repository was read in the second survey, not again |
| Spinoza, *Ethica*, Latin (Gebhardt text, [The Latin Library](https://www.thelatinlibrary.com/spinoza.html)) | Part I: D1-D8, A1-A7, P1-P13 and the demonstrations of P16, P28, P33, P36; Part II: D2, P8 with corollary, P13; Part V: P21-P40 with demonstrations and scholia |
| Elwes translation, Project Gutenberg 3800 | as in the second survey; not re-read in full |

**Not read in full.** The *Ethics* itself was not read through in either
language. Parts III and IV were not re-read against the Latin; their models rest
on the English and on earlier checks.

**Looked for and not obtained.** Della Rocca, "Spinoza's Substance Monism"
(2002), and Garrett, "Ethics IP5" (1990, reprinted 2018): the open copies tried
refused automated access (403), or no longer exist (404). The Kyoto survey of
Garrett's reading (Edamura) and the Crane and Sandler article on identity and
distinction returned an access-refused page. Garrett's reply on I, P5 is
therefore known only through Nakamura's account of it (section 2.3 and 8.5).

### Readings

- **A4.** The Latin says the knowledge of an effect "a cognitione causae dependet,
  et eandem involvit": it depends on, *and involves*, the knowledge of the cause.
  Both verbs run from effect to cause. Neither gives the converse, which
  Morrison's reconstruction avoids and which `p25_needs_converse` needs.
- **P5.** "Concedetur ergo non dari nisi unam ejusdem attributi", as Nakamura
  quotes it. Nakamura's all-attributes result (Della Rocca's PSR premise gives
  only "sharing every attribute implies identity") is our `AttrDiscernible`, the
  premise of `shareAll_iff_p5`. His models treat attributes as modes and set
  `expressesEternalEssence` true throughout (his own caveats F1, F2); ours keep
  attributes in a type of their own.
- **P33.** The Latin demonstration is not "given a necessary nature, ...". It
  argues that a different order would need a different divine nature, "ac
  proinde (per propositionem 11) illa etiam deberet existere", so there would be
  two Gods, against P14, corollary I. `Necessity.lean` states that step; it
  needs P11 read across worlds.
- **V, P23.** The demonstration passes from "in Deo datur idea quae corporis
  humani essentiam exprimit" to "aliquid necessario est quod ad essentiam mentis
  humanae pertinet (per propositionem 13 partis II)". But II, P13 says the object
  of the mind is "corpus ... actu existens et nihil aliud", and II, D2 counts as
  belonging to a thing's essence what, given, gives the thing. An idea given at
  every time does not do that for a mind that lasts as long as the body.
  Spinoza's own gloss in the scholium (the mind "quatenus ... involvit") is the
  repair; II, P8 corollary says the idea of what endures involves its existence.

### What was already known

| Result here | Prior work |
|---|---|
| P5 by the modes, with a countermodel for each of three premises | Nakamura lists the route through Garrett's reading as open (section 8.5); Garrett's own papers were not read, so we cannot say how far his argument is the one reconstructed |
| P33's demonstration needs P11 across worlds | none found; the search was short |
| V, P23 against II, P13 and II, D2; V, P33 needs a complete cause; V, P38 needs a measure | none searched. The literature on V, P21-P23 is large and unread here, and the objection is likely to have been made |
