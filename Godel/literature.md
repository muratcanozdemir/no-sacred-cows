# Literature survey: Gödel, the ontological proof and his notes on Hartshorne (24 December 2026)

Not systematic: a few web searches and the sources below, nothing borrowed or
paid for. “Full” means the text was read, “part” the relevant sections,
“summary” an abstract or search summary, “second hand” that it is known only
from another source named here or from general knowledge.

## Text

Gödel's manuscript is in English, so there is no translator.
Gödel's manuscript of 1970 (*Collected Works* III) was not obtained, nor was
Kanckos and Lethen's “The Development of Gödel's Ontological Proof” (2019), which
transcribes the earlier versions (the open copy is behind a block).

Read in full: Kanckos and Lethen, “Kurt Gödel's reception of Charles Hartshorne's
ontological proof”
([arXiv 2111.12562](https://arxiv.org/pdf/2111.12562)), which transcribes from the
Gabelsberger shorthand in the *Nachlass* two pages of Gödel's notes on Hartshorne's
*Logic of Perfection* (1962) and quotes the note in *MaxPhil* XIV p. 107 (“der schlechte
Weg”), in German and in the translation of *Collected Works* III, with Hartshorne's ten-line
proof and Schanno's shortened one. Those are the nearest to Gödel's own words obtained,
and the quotations on the site are from them, not from the manuscripts. Also read in full:
the four-page Benzmüller and Woltzenlogel Paleo abstract of Scott's axioms (arXiv
1308.4526, version 5). The axioms
are stated after Scott's version as Benzmüller's paper presents it, in our
words. What is said about the manuscript's definition of essence is from that
paper.

The four-page *Formalization, mechanization and automation* abstract of
Benzmüller and Woltzenlogel Paleo ([arXiv 1308.4526](https://arxiv.org/pdf/1308.4526))
was read in full: it gives Scott's axioms, definitions and theorems in the order
used here. The Stanford Encyclopedia's *Ontological Arguments*, the section on
Gödel's argument and on what positive properties could be, was read. Anderson's
paper of 1990 was not. `Godel/Variant.lean` follows the definitions of Fuenmayor
and Benzmüller's Isabelle theory `AndersonProof` (read in full), which verifies
the emendation as presented in Fitting's textbook, pp. 169–171; the textbook was
not read. Their theory of Fitting's own variant was read in part and is not
formalised here.

## Readings of the contested points

- **Which definition of essence.** Scott adds that an essence of x is had by x.
- **Modal collapse.** Sobel (1987) derives it. Anderson (1990), Anderson and
  Gettings (1996) and Fitting (2002) change axioms or definitions to avoid it.
  Kovač (2012) argues Gödel may have intended it. All four second hand.
- **Positivity.** Unexplained by the axioms. Gödel's notes ground it in value (“p better
  than not-p”) and Kanckos and Lethen connect that to Anselm's “whatever it is better to be
  than not to be” (Proslogion V and the reply), second hand for the Latin here.
- **What the collapse is.** Sobel reads “der schlechte Weg” as evidence that Gödel
  accepted the collapse; Kanckos and Lethen answer that the translation of “Wesen” as
  “essence” misleads. Benzmüller (2026, arXiv 2608.07578, abstract and introduction
  read) shows that given only that positivity is a modal ultrafilter, the collapse and
  the rigidity of positivity are equivalent, against Odifreddi and Gomes.
- **Hartshorne.** Gödel called Hartshorne's proof wrong (Wang, second hand); his notes
  show he knew it well and that the logic KB suffices for it.

## Earlier formalisations

This proof is one of the most formalised arguments there is: Benzmüller and
Woltzenlogel Paleo in Isabelle and Coq (2014), with the inconsistency of the
manuscript's version (2016), and Benzmüller's simplified variant (2022). Fuenmayor
and Benzmüller (2017) verify Anderson's and Fitting's variants and find the modal
collapse countersatisfiable. No result here is new. Fitting's variant is not
formalised here.

## Sources

- [Benzmüller, “A simplified variant of Gödel's ontological argument”](https://arxiv.org/pdf/2202.06264) (part)
- [Benzmüller and Woltzenlogel Paleo, “Formalization, mechanization and automation”](https://arxiv.org/pdf/1308.4526) (summary)
- [Kirchner, Benzmüller and Zalta on computer-explored variants](https://arxiv.org/pdf/2001.04701) (not read beyond search)
- [Fuenmayor and Benzmüller, “Types, Tableaus and Gödel's God in Isabelle/HOL”](https://isa-afp.org/entries/Types_Tableaus_and_Goedels_God.html) (the Anderson theory in full)
