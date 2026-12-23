# Literature survey: Gödel, the ontological proof (20 December 2026)

Not systematic: a few web searches and the sources below, nothing borrowed or
paid for. “Full” means the text was read, “part” the relevant sections,
“summary” an abstract or search summary, “second hand” that it is known only
from another source named here or from general knowledge.

## Text

Gödel's manuscript is in English, so there is no translator.
Gödel's manuscript of 1970 (*Collected Works* III) was not obtained. The axioms
are stated after Scott's version as Benzmüller's paper presents it, in our
words. What is said about the manuscript's definition of essence is from that
paper.

The four-page *Formalization, mechanization and automation* abstract of
Benzmüller and Woltzenlogel Paleo ([arXiv 1308.4526](https://arxiv.org/pdf/1308.4526))
was read in full: it gives Scott's axioms, definitions and theorems in the order
used here. The Stanford Encyclopedia's *Ontological Arguments*, the section on
Gödel's argument and on what positive properties could be, was read. Anderson's
paper of 1990 was not, and `Godel/Variant.lean` is a reconstruction in its spirit,
not Anderson's definitions.

## Readings of the contested points

- **Which definition of essence.** Scott adds that an essence of x is had by x.
- **Modal collapse.** Sobel (1987) derives it. Anderson (1990), Anderson and
  Gettings (1996) and Fitting (2002) change axioms or definitions to avoid it.
  Kovač (2012) argues Gödel may have intended it. All four second hand.
- **Positivity.** Unexplained by the axioms.

## Earlier formalisations

This proof is one of the most formalised arguments there is: Benzmüller and
Woltzenlogel Paleo in Isabelle and Coq (2014), with the inconsistency of the
manuscript's version (2016), and Benzmüller's simplified variant (2022). No
result here is new. Anderson's and Fitting's variants are not formalised here.

## Sources

- [Benzmüller, “A simplified variant of Gödel's ontological argument”](https://arxiv.org/pdf/2202.06264) (part)
- [Benzmüller and Woltzenlogel Paleo, “Formalization, mechanization and automation”](https://arxiv.org/pdf/1308.4526) (summary)
- [Kirchner, Benzmüller and Zalta on computer-explored variants](https://arxiv.org/pdf/2001.04701) (not read beyond search)
