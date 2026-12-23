# Literature survey: Hume (19 December 2026, three passes)

Done before any Lean. Not systematic: nine web searches, the sources below, and
text searches in four primary works.

## What is formalised, and from what text

*An Enquiry concerning Human Understanding*, Project Gutenberg 9662, all twelve
sections, paragraphs numbered 1 to 132 as in that file. "§4 ¶30" is Section IV,
paragraph 30. Hume wrote in English, so there is no translator.

## How much was read

| Source | Read |
|---|---|
| Hume, *Enquiry* (Gutenberg 9662) | all 132 paragraphs and their footnotes; not the index |
| P. Millican, "The Logic of Hume's Sceptical Doubts" (2001), [PDF](https://davidhume.org/scholarship/papers/millican/2001%20Logic%20of%20Hume%27s%20Doubts.pdf) | all |
| P. Millican, "Earman on Hume on Miracles", [PDF](https://davidhume.org/scholarship/papers/millican/2013_Millican_Earman_Miracles.pdf) | all |
| P. Millican, "Hume's Sceptical Doubts concerning Induction" (2002), [PDF](https://davidhume.org/scholarship/papers/millican/2002_Chapter4.pdf) | §4, part of §5 to §8 (to the start of §7.1, then §7.2), §10.2 to §11 and the start of §12; §§1-3, 9 and 10.1 not read |
| J. Earman, *Hume's Abject Failure* (2000), [PDF](https://sites.pitt.edu/~jearman/Earman2000HumeAbjectFailure.pdf) | pp. 38-42 (the maxim); the rest searched, not read |
| [SEP, L. Henderson, "The Problem of Induction"](https://plato.stanford.edu/entries/induction-problem/) | introduction to §4.2; §5 and §6 by summary |
| [SEP, "David Hume"](https://plato.stanford.edu/entries/hume/) | introduction to part of §2.3 |
| [SEP, "Hume on Religion"](https://plato.stanford.edu/entries/hume-religion/) | §§1-3 and part of §4 |
| [SEP, "Miracles"](https://plato.stanford.edu/entries/miracles/) | §§1 to 3.1.2 |
| P. Millican, "Weighing Up Hume's 'Of Miracles'" (2025) | all |
| P. Millican, "Hume on Free Will and Moral Responsibility" (2023) | §§1-7 and most of §8 |
| P. Millican, "Hume's Fork, and his Theory of Relations" (2017) | §6, the start of §7 and the note on the Fork's own status |
| P. Millican, "Hume, Naturalism and Scepticism" (2025) | §§1-3 and part of §4 |
| P. Millican, "Hume as Regularity Theorist" (2024) | the conclusion |
| D. Garrett and P. Millican, *Reason, Induction and Causation* (IASH, 2011) | the opening exchange on induction |
| R. Price, *Four Dissertations* (1767), [scan](https://archive.org/details/fourdissertation00pric) | the lottery passage, about pp. 410-12 |
| A. Ahmed, "Hume and the Independent Witnesses" (2015), [accepted version](https://www.repository.cam.ac.uk/handle/1810/256395) | §§1-4 and the start of §5 |
| D. O'Brien, "Humeanism and the Epistemology of Testimony" (2020) | §1 and the start of §2 |
| J. Norton, "A Material Solution to the Problem of Induction" (2009) | the opening pages |
| J. Butler, *Analogy of Religion* (Gutenberg 53346) | a passage of II.ii found by search |
| G. Campbell, *Dissertation on Miracles* (1766 scan) | passages found by search |
| Hume, *Dialogues concerning Natural Religion* (Gutenberg 4583) | Part II in full (fourth pass) |
| Locke, *Essay* (Gutenberg 10615, 10616) | passages found by search |
| Berkeley, *Principles* (Gutenberg 4723) | passages found by search |
| Hume, *Treatise* (Gutenberg 4705) | 1.3.6 and 1.3.14 in full (fourth pass); other passages found by search |

Millican's papers are at [davidhume.org](https://davidhume.org/scholarship/millican);
others there were not opened.

**Not read:** Stove (1965, 1973); Beauchamp and Rosenberg (1981); Baier (1991);
Garrett (1997); Owen (1999); Strawson (1989); Wright (1983); Coady (1992). The
Internet Archive has scans of most of these for loan to account holders only; none
was borrowed. No open copy was found, in one search each, of Kail (2007), Winkler
(1991) or Okasha (2001). Sober was not searched for separately. Where one is
named below it is at second hand, from the sources above.

## Earlier formalisations

One search for a machine-checked treatment of Hume in Lean, Isabelle or Coq
found none. That is weak evidence that there is none. There is much formal but
not machine-checked work: Stove's probabilistic reconstruction, Bayesian
readings of the miracles essay (Gillies, Sobel, Earman, Holder, Millican, at
second hand except the last two), no-free-lunch theorems (Wolpert) and formal
learning theory (Kelly, Schulte), these last known only from the summary of the
SEP induction entry.

## Readings of the contested premises

### "Founded on reason" (§4)

| Reading | Held by (as reported by Millican 2001) |
|---|---|
| Inductive inference is not deductively valid, so unwarranted | Flew, Stove |
| Not deductively valid, so the deductivist idea of reason is rejected | Beauchamp, Baier |
| We are not caused to infer by any argument that induction is reliable | Garrett, Noonan |
| The inference uses no intermediate steps | Owen |
| No source of evidence gives insight into why inferences should be reliable | Millican, Winkler |

The SEP entry adds Okasha (demonstrative = a priori premises) and Salmon
(demonstrative = deductive).

### The Uniformity Principle

Millican states it as: similar causes can be expected in future to have similar
effects. SEP says the argument can be run without it, directly about one
inference. Treatise 1.3.6 states it as "that instances, of which we have had no
experience, must resemble those, of which we have had experience".

### Where Section IV has a gap

Millican (2002, §7.2): Hume rules out demonstrative arguments and arguments
from experience, but not a priori probabilistic reasoning. Whether such
reasoning can support the principle is disputed. Millican lists Laplace, De
Finetti, Harrod, Williams, Stove, Mackie and Blackburn as having tried.

### Necessary connexion and the two definitions (§7)

| Reading | Held by (SEP) |
|---|---|
| "Old Humean": no objective necessary connexion, or none conceivable | Winkler, Millican |
| "New Humean": such a connexion is conceivable and possible | Wright, Strawson, Kail |
| The two definitions are not equivalent, co-intensive or co-extensive | common |
| Construed properly they are co-extensive | Garrett (1997) |

### The missing shade of blue (§2)

Hume's counterexample to the Copy Principle. SEP: Hume is unperturbed because
the case involves gradation; it cites Fogelin, Garrett and Durland.

### Testimony and miracles (§10)

| Reading of the maxim (¶91) | Held by |
|---|---|
| Token: the report makes the miracle more likely than not. Correct but trivial | Earman; Campbell said as much in 1762 |
| Type: the kind of testimony is less often false than the event is frequent. Not trivial | Millican |
| The type reading, taken strictly, is false (race results, lotteries) | Millican, after Butler, Campbell and Price |
| Revised: the false report of *that* kind of event must be less probable than the event | Millican's proposal |
| Enough independent witnesses overcome any prior | Babbage, Holder, Earman |
| Independence is plausibly always violated | Ahmed; Millican adds it must be *known* |

### A providence (§11) and scepticism (§12)

SEP "Hume on Religion" reports the argument that the universe is a single
effect, outside any species. No reply to §11 was found in what was read. On the
external world SEP reports readings of Hume's scepticism from deep (Winkler) to
naturalist (Garrett); it treats the *Treatise* more than §12.

### Replies to the second horn (SEP)

| Reply | Held by | Objection reported |
|---|---|---|
| Probability from a prior over hypotheses or runs | Bayes, Laplace, Carnap | the prior is where the empirical assumption enters |
| Most samples match, so this one probably does | Williams, Stove | the last step needs a prior (Hacking, Maher); randomness of the sample (Brown, Will, Giaquinto) |
| No single principle, so no circle | Sober, Okasha, Norton | a regress takes its place (Schurz and Thorn) |
| Rule-circularity is not vicious | Cleve, Papineau | counter-induction supports itself too (Salmon) |
| Uniform credence over all futures | White, against it no-free-lunch | expected error one half (Wolpert; Schurz) |

Goodman's "grue" is reported there as showing that the principle cannot be
stated for every predicate.

Millican (2002) on two points: in §4.1 Hume's premise is not mere conceivability
of the cause without the effect (Stove's deductivist reading) but that a priori
the pairing is arbitrary; and the Uniformity Principle differs from "the same
cause always produces the same effect" (Treatise, T 173-4).

### Miracles, liberty, the Fork (third pass)

- **Millican (2025) on the maxim.** It is committed to an *Independence
  Assumption*: a kind of testimony is true or false at rates independent of the
  event. It gets a yes-or-no test right and is "consistently out" where a report
  can be false in several ways. His revision asks for the probability of that
  false report. He also holds that rarity and miracle should be kept apart: what
  justifies rejecting miracle reports is the lack of evidence for anything
  supernatural, not the proof of the law violated.
- **Price (1767)** argues that testimony wrong once in ten times communicates its
  probability to any event, and puts a newspaper's report of a lottery drawing to
  anyone who rejects reports of what is rarer than a falsehood.
- **Liberty.** Millican (2023) reads "hypothetical liberty" as two-way: had I
  willed otherwise I would have done otherwise. Hume's account of responsibility
  rests on that and not on the will's being undetermined. He judges the argument
  for determinism "by no means compelling".
- **Definitions of cause.** Millican (2024) holds that causal necessity is for
  Hume objective regularity, and that the transition to the second definition is
  "a fudge".
- **The Fork.** Whether it condemns itself is an "old chestnut": Millican (2017)
  inclines to call it a conceptual truth, and notes other options.
- **§12.** Millican (2025) reads the answer to the Pyrrhonist as an argument, not
  a mere appeal to nature: our faculties have default authority, and the sceptic
  can offer no benefit for withdrawing it.
- **Induction.** Garrett (2011): the conclusion is about what causes probable
  inferences, namely no mediating inference. Millican there accepts that the
  notion of reason in the argument is Hume's own, though broader than a faculty
  of inference. Millican (2021) no longer reads "a priori" in Section IV as
  allowing current awareness, as he did in 2002.

### Testimony, independence, induction (search for the rest)

- **Ahmed (2015)** grants that witnesses may be causally independent and denies
  that this makes their reports independent given the facts: one report should
  raise our estimate of the next even when we know what happened. Against him
  stands the argument of Babbage, Holder and Earman.
- **Butler** replies to the weighing of odds that any particular common story,
  Caesar's say, has a presumption of millions to one against it before testimony.
- **Campbell** denies that testimony gets its authority only from experience: it
  has "a natural and original influence on belief", greatest in children.
- **O'Brien (2020)** reports that Hume is usually read as reducing testimony to
  induction, and argues against that reading from the *Treatise*.
- **Norton (2009)** holds that inductions are licensed by local facts and not by
  any universal rule, so that the problem cannot be set up.

## What was already known

| Result here | Prior work |
|---|---|
| Past agreement does not fix the future | Hume himself; standard |
| The gap for a priori probability, and that the choice of prior decides | Millican; the SEP entry; Carnap's measures; no-free-lunch |
| Laplace's rule gives (n+1)/(n+2) | Laplace 1814 |
| The two definitions come apart | common; see above |
| "If the first had not been" is not constant conjunction | the basis of counterfactual theories (D. Lewis 1973, not read) |
| Uniformity in every respect is inconsistent | Goodman 1955 |
| A regress in place of the circle | Sober; Okasha |
| Samples match populations, and why that is not enough | Williams, Stove; Hacking, Maher |
| The missing shade refutes the Copy Principle as universal | Hume himself |
| The token reading of the maxim is trivial | Earman, Campbell |
| The type reading fails on lotteries | Millican, Price |
| The maxim is too strict, not too lenient | implicit in Millican 2025 |
| Independent witnesses | Babbage 1837 |
| Causal independence of witnesses is not enough | Ahmed 2015 |
| Liberty as "could if he chose" is not liberty to choose | a standard reply to conditional analyses (not read here) |
| The Fork may condemn itself | a standard objection to verificationism (not read here) |
| Infinite divisibility implies no infinitesimals | modern mathematics |

Nothing in the list of results is claimed as new. Where the site marks a finding
"No precedent found" or "Not searched", read that as a short search.

## Sources for added premises

Quoted from texts opened here:

- Locke, *Essay* II.xxi.1: the idea of power comes from observing changes and
  "concluding from what it has so constantly observed to have been, that the
  like changes will for the future be made". The uniformity principle assumed.
- Locke, II.xxi: liberty is a power "to do or forbear any particular action,
  according to the determination or thought of the mind".
- Locke, IV.xv-xvi: we should "proportion the assent to the different evidence
  and probability of the thing"; the King of Siam and the Dutch ambassador, the
  source of Hume's Indian prince.
- Berkeley, *Principles* I.10: "extension, figure, and motion, abstracted from
  all other qualities, are inconceivable".
- Locke, II.xxvii.9: it is "impossible for any one to perceive without
  perceiving that he does perceive"; IV.xiv.1: "He that will not eat till he has
  demonstration that it will nourish him" will "sit still and perish";
  IV.xvi.13: supernatural events "suitable to ends aimed at" by God may be the
  fitter to procure belief.
- *Treatise* 1.2.2: "whatever the mind clearly conceives includes the idea of
  possible existence"; 1.3.2: "It is only causation, which produces such a
  connexion"; 1.3.12, 1.3.15, 1.4.1 and 3.1.2, on hidden contrary causes, rules
  for judging causes, natural necessity of belief and moral feeling.
- *Treatise* 1.3.3 on the causal maxim; 1.3.6 on the uniformity principle and
  "probability is founded on the presumption of a resemblance"; 1.3.14:
  "necessity is something, that exists in the mind, not in objects".

## Fourth pass: the *Treatise* arguments the *Enquiry* shortens (23 December 2026)

Text: Gutenberg 4705, 1.3.6 and 1.3.14, read in full.

- **1.3.6 has three arguments that Section IV does not state.** The circle in one
  sentence: "probability is founded on the presumption of a resemblance ... and
  therefore it is impossible this presumption can arise from probability. The
  same principle cannot be both the cause and effect of another". A regress of
  powers: grant that past production implies a power, and ask why the same power
  is present now; the answer "gives still occasion to a new question of the same
  kind, even in infinitum". And the conclusion that the inference "depends
  solely on the union of ideas", i.e. association.
- **1.3.14 argues necessity into the mind** from the independence of instances:
  repetition "discovers nothing new" in the objects, "the one might have existed
  and communicated motion, though the other never had been in being", so the
  idea of power must come from a determination in the observer. The occasionalist
  passage runs the copy principle against the Cartesians: if no impression has
  power, the idea of a deity's power has none either.
- In Lean (`Hume/Treatise.lean`): the circle as a closure that never reaches
  uniformity from experience, and what a prior needs (a rule from prior to
  principle, not the prior alone); the regress as a tower of claims, ungrounded
  unless some level stops; repetition as presenting nothing new to the objects
  while the mind's determination grows; the occasionalist argument, which needs
  the copy principle.

- **Dialogues, Part II (read in full).** Philo grades analogy by likeness ("wherever
  you depart, in the least, from the similarity of the cases, you diminish
  proportionably the evidence"), denies that a part is a rule for the whole,
  and presses that the universe is "single, individual, without parallel, or
  specific resemblance". He allows that order from matter and from mind are
  equally possible before experience. Cleanthes answers with the Copernican case;
  Philo's reply is that astronomers found other earths. In Lean
  (`Hume/Dialogues.lean`): likeness as agreement of features, with a demand that
  the cases do not fix; an empty record of worlds; likelihood weights that move
  only when the likelihoods differ. Parts V, X, XI and XII were not read.
