# Literature survey: Kant, *Groundwork* (19 December 2026)

Not systematic: about fifteen web searches, the sources below,
and nothing borrowed or paid for.

## What is formalised, and from what text

*Groundwork of the Metaphysics of Morals* (1785), in T. K. Abbott's translation,
*Fundamental Principles of the Metaphysic of Morals*, Project Gutenberg 5682:
the Preface, all three Sections and the Concluding Remark. Paragraphs are
numbered as they come in that file. The German (Akademie edition IV, korpora.org) was read for the passages
named below: IV 421-424 (the formula and the four examples), 429 and 436 (the
formula of humanity and the unity of the three formulas) and 449-450 (the
circle); the rest was not, so nothing else turns on a German word. Where Abbott and later translators differ in a way that
matters, this is said.

## How much was read

| Source | Read |
|---|---|
| Kant, *Groundwork*, tr. Abbott (Gutenberg 5682) | all, with its footnotes |
| Kant, *Grundlegung*, Akademie IV 385-463 (korpora.org) | fetched in full; read in German at IV 421-424, 429, 436, 449-450 |
| R. Johnson and A. Cureton, ["Kant's Moral Philosophy"](https://plato.stanford.edu/entries/kant-moral/), SEP | §5, §6 to §9, the opening of §10, §11 and §14 in part |
| C. Korsgaard, ["Kant's Formula of Universal Law"](https://dash.harvard.edu/handle/1/3201869), *Pacific Philosophical Quarterly* 66 (1985) | the introduction, the logical, teleological and practical readings, the two tests and natural actions, and the conclusion; a few pages between not opened |
| A. Wood, ["The Supreme Principle of Morality"](https://web.stanford.edu/~allenw/webpapers/SupremePrincipleMorality.pdf) | the pages on the universal law formulas and the start of the Formula of Humanity |
| P. Kleingeld, ["Contradiction and Kant's Formula of Universal Law"](https://doi.org/10.1515/kant-2017-0006), *Kant-Studien* 108 (2017) | all |
| Kant, *Critique of Practical Reason*, tr. Abbott (Gutenberg 5683) | Book I, ch. I, part of §III, §IV, §V to §VII |
| S. Tenenbaum, "The Idea of Freedom and Moral Cognition in Groundwork III" (author's copy) | passages found by search |
| E. Roussel and L. Demey, on games in the realm of ends | passages found by search |
| L. Singh, ["Automated Kantian Ethics"](https://arxiv.org/abs/2207.10152) (2022) | the introduction and the start of §4 |
| T. Olson, ["Formalizing Kantian Ethics: FULL"](https://arxiv.org/abs/2604.14254) (2026) | the introduction, related work and conclusion |
| F. Lindner and M. Bentzen, ["A Formalization of Kant's Second Formulation"](https://arxiv.org/abs/1801.03160) | the introduction in part and the conclusion |

**Known from a summary or abstract only:** O'Neill, *Acting on
Principle* (1975); Braham and van Hees, "The Formula of Universal Law: A
Reconstruction", *Erkenntnis* 80 (2015), title and listing only; H. Allison,
"Morality and Freedom: Kant's Reciprocity Thesis" (1986); J. Timmermann, "Value
without Regress" (2006); Kerstein's and Kahn's criticisms of the regress
argument; R. Henson (1979) and B. Herman on motives that overdetermine.

**At second hand, from the sources above:** Mill, Hegel, Bradley, Dietrichson,
Paton, Kemp, Herman on murder, Hill, Rawls, Kroy (1976).

**Not read:** the *Critique of Practical Reason* and *Metaphysics of Morals*;
Paton (1947); O'Neill; Herman (1993); Wood (1999); Allison (1990, 2011);
Timmermann (2007); Schönecker and Wood (2015); Henrich; Parfit (2011).

## Earlier formalisations

Kant has been formalised before, and by machine.

- Kroy (1976): partial, in Hintikka's possible-worlds logic, of the first two
  formulas (from Olson, who says it amounts to a Golden Rule).
- Lindner and Bentzen (2018): the Formula of Humanity, in causal models, with
  two readings of "treated as a means". Implemented.
- Singh (2022): the Formula of Universal Law as an added axiom of Carmo and
  Jones's deontic logic, in Isabelle/HOL; maxims are circumstance, act and goal,
  after O'Neill.
- Olson (2026): the Formula of Universal Law in a quantified modal logic of his
  own, on a practical-contradiction reading.
- Braham and van Hees (2015): a formal reconstruction, not machine-checked so
  far as the listing shows.

One search for a Lean version found none. That is weak evidence.

The difference here: these build a theory in which the test can be applied. We
check the arguments of one book, in order, and ask of each what it needs.

## Readings of the contested premises

### The contradiction in conception (second Section)

| Reading | The contradiction is that | Held by |
|---|---|---|
| Logical | in the universalised world the action could not exist or be conceived | Dietrichson, Kemp, Wood on false promises (as reported by Korsgaard) |
| Teleological | the universal law would not fit a system of natural purposes | Paton; Beck in part; Aune (as reported by Korsgaard) |
| Practical | the maxim would no longer achieve its own purpose if everyone used it | Korsgaard; O'Neill in a version |
| Volitional self-contradiction | willing the maxim as one's own and, at the same time, as law is willing A and not-A | Kleingeld |

Known difficulties, none of them ours:

- The logical reading has trouble with natural actions such as killing, which no
  amount of use makes impossible (Korsgaard, after Dietrichson).
- The practical reading has trouble with killing from revenge or hatred, and
  with the suicide, whose purpose universal practice does not defeat
  (Korsgaard).
- The teleological reading needs a purpose the agent is bound to will; without
  one, the suicide may will the instinct and its purpose away (Korsgaard).
- Hegel: a world without deposits contains no contradiction. Bradley: by the same
  argument "succour the poor" is self-defeating. Korsgaard answers both.

Kleingeld's reading has two premises besides: the law is known to be the law,
and whoever wills x, knowing that it implies y, wills y. Her egoist wills both to
be helped and that no one help; no essential purpose is needed. She says herself
that this does not condemn one who refuses both to give and to take help. She
sets aside false positives and negatives, and the relation of the formulas.

### The maxim

Which description of the action is tested decides the result (Anscombe; O'Neill
and Herman propose remedies). Wood holds that as a general criterion the test
"systematically yields both false positives and false negatives", and that Kant
does not use it as a general decision procedure.

### The contradiction in the will

The SEP entry: "cannot will" needs purposes a rational will must have. Kant's
claim that one wills that all one's talents be developed is more than the
argument needs or can support; that some talent of someone's be developed would
do, with happiness as a necessary end and the hypothetical imperative.

### The exception and the contradiction in the will

Kant, IV 424 (German): "wenn wir alles aus einem und demselben Gesichtspunkte,
nämlich der Vernunft, erwögen, so würden wir einen Widerspruch in unserm eigenen
Willen antreffen". But we view the act once from reason and once from a will
affected by inclination, "so ist wirklich hier kein Widerspruch, wohl aber ein
Widerstand der Neigung (antagonismus)", so that universality becomes mere
generality. Abbott has this, but the point is easy to pass over. It bears on the
volitional reading (Kleingeld), which reads the transgressor's fault as a
contradiction in his will: that needs one standpoint. Whether the literature
draws this consequence was not searched.

### The Formula of Humanity and the regress

Kant says rational nature is an end in itself, "stated here as a postulate"
(¶108 footnote). Korsgaard reconstructs a regress on the conditions of value.
Critics include Kerstein, Kahn, Timmermann and Allison (from summaries).

### The equivalence of the formulas

The SEP entry gives three senses: same meaning, interderivable, or the same
duties. It calls the last the most straightforward, and notes that the text
mostly derives each formula from the one before. Wood calls the later
formulas "richer and more definitive", while noting that Kant argues they are
essentially equivalent.

Wood also holds that "each involves the other two", which Abbott has, is a
mistranslation: the text says only that one of them unites the other two, and he
takes that one to be the formula of autonomy. The German (IV 436) confirms the
grammar: "deren die eine die anderen zwei von selbst in sich vereinigt". Which
formula is the one is not said in that sentence.

### Motive and moral worth (first Section)

Whether an action has moral worth if inclination is also present: Henson reads
duty as sufficient by itself; Herman as the primary motive. Schiller's joke is
the oldest objection.

### The third Section

Allison: freedom and the moral law imply each other (the reciprocity thesis),
and Section III contains a flawed deduction. Kant raises the charge of circle
himself (¶176; IV 450: "eine Art von Cirkel"; freedom and self-legislation are
"Wechselbegriffe", which can serve only to bring seemingly different
representations of one object to one concept, as fractions of equal value to
lowest terms) and answers it with two standpoints (¶177-182). Whether the
answer is a proof is disputed; Kant gave a different one in the second
*Critique*. There (§V, §VI) freedom and the unconditional law imply each other,
and it is the law we know first: we judge that we can because we ought.

Tenenbaum argues that theoretical spontaneity, even if it put us in the
intelligible world, would not show that we have a will that is free.
Whether "universal form" yields morality or also admits egoism is the old gap
in the reciprocity argument; Allison's discussion of it was not obtained.

## What is already known, of what we plan

Expect none of this to be new:

- that the universal law test needs the maxim fixed, and passes some wrong
  maxims and fails some harmless ones;
- that the three readings of contradiction come apart, on natural actions and on
  suicide;
- that the talents and beneficence arguments need necessary ends;
- that the Formula of Humanity rests on a premise the second Section does not
  argue for;
- that the test forbids harmless coordinating maxims;
- that autonomy and the moral law are claimed equivalent given freedom, and that
  freedom is assumed "only as an idea".

What a formalisation can add is the exact list of premises each argument needs,
and countermodels showing that each is needed.
