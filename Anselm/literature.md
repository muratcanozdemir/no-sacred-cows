# Literature survey: Anselm, *Proslogion* II to XI, Gaunilo and the reply (24 December 2026)

Not systematic: a few web searches and the sources below, nothing borrowed or
paid for. “Full” means the text was read, “part” the relevant sections,
“summary” an abstract or search summary, “second hand” that it is known only
from another source named here or from general knowledge.

## Text

S. N. Deane's translation (1903), from a scan at
[archive.org](https://archive.org/details/cu31924014583540). Read: *Proslogion*
II to IV, Gaunilo's reply on behalf of the fool, and Anselm's answer, chapters I
to V. The rest of the *Proslogion*, which derives the attributes, is not
formalised, except XV.

The Latin of the *Proslogion* ([thelatinlibrary.com](https://www.thelatinlibrary.com/anselmproslogion.html))
was read in full, and II to IV, V to XI and XV against Deane's translation. The
Latin of Gaunilo's *Liber pro insipiente* and of Anselm's *Liber apologeticus
contra Gaunilonem* (chapters I to X; the Migne text, from a PDF on a third-party
site, not Schmitt's critical edition) was read in full, and compared with
Deane's English of the reply. Not read: Schmitt's edition and the
Charlesworth facing-page edition; the *Monologion* and *De veritate*. From the Latin: IV's distinction is between thinking the word and
understanding the thing (“aliter cogitatur re, cum vox eam significans
cogitatur, aliter cum id ipsum quod res est intelligitur”); II's step is
that what is in the understanding alone “potest cogitari esse et in re”;
and XV says God is “quiddam maius quam cogitari possit”, which the model
reads as understood by description and not grasped as it is.

## Readings of the contested points

- **What II's premise about greatness says.** That existing in reality is
  greater than existing only in the understanding. Oppenheimer and Zalta (1991,
  full in part) read it as: if the thing described does not exist, something
  greater can be conceived, and in 2011 (part) find this one premise enough.
  Millican (2004, summary) argues against that line. Kant denies that existence
  adds to a concept (second hand).
- **Modal or not.** Barnes (1972) and Oppenheimer and Zalta: II is not modal.
  Lewis (1970, second hand) reads “can be conceived” with worlds and finds an
  invalid reading with good premises or a valid one with question-begging ones.
  Eder and Ramharter (2015, summary) use an operator for “it is conceivable
  that”. Malcolm and Hartshorne locate a second, modal argument in III and the
  reply (second hand).
- **A second argument in the reply.** Malcolm (1960, second hand) finds in the
  reply, and in *Proslogion* III, an argument from necessary existence that
  Hartshorne (1941) takes up. The Latin of the reply's first chapter gives the
  step in Anselm's own words: what can be conceived and does not exist, were it
  to exist, could fail to be. Modelled in `Anselm/Modal.lean`; the symmetry
  problem, that the premises can be run backward, is in the Stanford
  Encyclopedia article (read in full for the modal section), citing Leftow
  (2005) for the weaker logic B.
- **The criterion of IV.** “Illa omnia et sola” (reply IV, Latin read) is
  the claim that what can be conceived not to exist is just what has a beginning,
  an end or parts; read here as a claim about what exists necessarily. No
  commentary on the converse half was found in the sources read.
- **Whether perfections fit together.** Leibniz's objection to Descartes, as
  summarised in the Stanford Encyclopedia article (read), applies to
  *Proslogion* V, “quidquid melius est esse quam non esse”. Chapters VI to XI
  (Latin and Deane read) are Anselm's replies for sensibility, omnipotence,
  mercy and justice; the modelling of VIII and X (“secundum nos”, “secundum te”)
  is in `Anselm/Perfection.lean`. No secondary reading of those chapters was
  consulted.
- **The island.** That Gaunilo's island can be resisted, because greatness in
  islands has no highest degree, is Plantinga's (1974, second hand). The
  Stanford Encyclopedia's section on parodies was read.

## Earlier formalisations

- Oppenheimer and Zalta, “On the logic of the ontological argument” (1991) and
  “A computationally-discovered simplification” (2011), the latter with Prover9.
- Rushby, a PVS verification of their reading (summary).
- A title, *Anselm's God in Isabelle/HOL*, seen only in a bibliography.

No Lean formalisation turned up in one search.

## What is already known

Validity of II from two premises; that the premises carry the conclusion; that
the argument needs connectedness for “the” being. The countermodels here are
elementary and are not offered as new.

## Further secondary literature (25 December 2026)

From the Stanford Encyclopedia's *Ontological Arguments* (read in part; the works
are second hand unless listed above).

- **Lewis's verdict.** Every ontological argument is invalid or question-begging,
  and many have two readings, one of each kind. `actual_reading` and
  `conceived_reading_needs_actuality` in `Anselm/Modal.lean` are that pattern for
  II.
- **Defenders.** Matthews and Baker (2010), Lowe (2007), Nagasawa (2017),
  Campbell (2018) and Leftow (2022) defend versions. None of these was read.
- **General critiques.** Oppy (1996) and Sobel (2004). Not read.
- **Parodies.** The entry holds that each parody is tied to one formulation and
  bears only on it.

## Sources

- [Oppenheimer and Zalta 1991](https://mally.stanford.edu/Papers/ontological.pdf)
- [Oppenheimer and Zalta 2011](https://mally.stanford.edu/Papers/ontological-computational.pdf)
- [Stanford Encyclopedia: Ontological Arguments](https://plato.stanford.edu/entries/ontological-arguments/) (part)
- [Eder and Ramharter 2015](https://link.springer.com/article/10.1007/s11229-015-0682-8) (summary)
