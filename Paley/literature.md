# Literature survey: Paley, *Natural Theology* I to VI and XXII to XXVI (24 December 2026)

Not systematic: a few web searches and the sources below, nothing borrowed or
paid for. “Full” means the text was read, “part” the relevant sections,
“summary” an abstract or search summary, “second hand” that it is known only
from another source named here or from general knowledge.

## Text

Paley wrote in English, so there is no translator.
*Natural Theology* (1802),
[scanned at archive.org](https://archive.org/details/naturaltheo00pale),
chapters I and II read in full and the opening of III. OCR errors are corrected
by hand; omissions are marked. Chapter IV (succession) and chapter V (the
application continued: imperfection, superfluous parts, the answers from chance,
from the survival of the fit, from use arising out of the parts, from a principle
of order, and from our ignorance) were read in full from the same scan; chapter VI
(the argument cumulative) was read afterwards, and so were chapters XXII (astronomy),
XXIII (the personality of the Deity), XXIV (the natural attributes), XXV (unity) and
the opening propositions and the discussion of chance in XXVI (goodness), in full from the
same scan. Chapters VII to XXI, the anatomical and other cases, were read only in their
headings; they give instances, not arguments. `Paley/Attributes.lean` formalises VI and XXII
to XXVI. `Paley/Chance.lean` formalises what chapter V
says of the survivors answer and of imperfection and ignorance.

## Readings of the contested points

- **The form of the inference.** Analogy (the usual reading, which Hume's
  objections target), deduction from a premise that contrivance needs a
  contriver, or inference to the best explanation. The Stanford Encyclopedia
  (part) argues that Paley is not arguing by analogy. Sober (summary) reads a
  likelihood argument.
- **Hume.** *Dialogues* II to VIII, earlier than Paley (second hand).
- **Darwin.** Selection as a third explanation.

- **Fine-tuning before its name.** Chapter XXII argues choice from three propositions:
  attraction was indifferent to laws, the admissible laws lie in narrow limits among
  infinitely many, and the actual law is the best. The standing objection is that equal
  weight to infinitely many laws is no probability (McGrew, McGrew and Vestrup, 2001, second
  hand; restated in the Stanford Encyclopedia's *Fine-Tuning*, section 2.2, read). Paley himself considers the emanation account that would fix the law by necessity.
- **Unity.** Paley says the argument “goes no further than to a unity of counsel” and does
  not exclude subordinate agents. Hume's *Dialogues* V presses many designers (second hand).
- **Goodness.** Two propositions: contrivances are mostly beneficial, and pleasure was added
  where pain would have served. Evil is met by “chance in the midst of design”, undesigned
  by-effects of designed ends, and by the observer's ignorance.

## What is already known

All of it. The selection model is a toy and shows only the form of the point.

## The observer's share (25 December 2026)

Read: sections 2.2 and 3.1 to 3.2 of the Stanford Encyclopedia's *Fine-Tuning*.
The papers are second hand.

- Sober (2003, 2009): the likelihoods must be taken given that we exist, and then
  both are one, so the mark favours neither hypothesis.
- Leslie (1989): a prisoner who survives a firing squad may still ask whether the
  marksmen meant to miss. Weisberg (2005): the selection effect is only "if we
  exist, the constants are right", which leaves the inequality standing. Kotzen
  (2012) counts information about how we came to observe as evidence.

`Paley/Observer.lean` shows both halves: given existence the likelihoods tie
whatever the hypotheses are; given the conditional nothing is removed. The dispute
is over which to condition on, and neither calculation settles it.

## Sources

- [Stanford Encyclopedia: Teleological Arguments](https://plato.stanford.edu/entries/teleological-arguments/) (part)
- [Sober, “The design argument”](https://typeset.io/pdf/the-design-argument-ibc92n09pw.pdf) (summary)
- [Stanford Encyclopedia: Fine-Tuning](https://plato.stanford.edu/entries/fine-tuning/) (part)
