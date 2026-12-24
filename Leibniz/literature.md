# Literature survey: Leibniz, *Monadology* (19 December 2026)

Not systematic: about a dozen web searches, the sources below, and nothing
borrowed or paid for. None of the standard monographs was obtained.

## What is to be formalised, and from what text

*Monadology* (1714), 90 sections, in Robert Latta's translation (Oxford, 1898),
from a [transcription](https://hume.ucdavis.edu/kant/MONADOLO.HTM), with a
[scan of the book](https://archive.org/details/monadologyotherp00leib_2) to check
it against. The transcription has not yet been collated with the scan. The
French (Gerhardt's text) was read too.

## Readings of the contested premises

**The simple substances (§2).** "There must be simple substances, since there
are compounds." The inference rests on a compound being a collection of simples.

- Rutherford: a grounding argument. What has parts borrows its reality, so on
  pain of regress something does not borrow. Monads are requisites of matter,
  not parts of it, because matter is divided without end (§65).
- Levey (as Rutherford reports him): the argument gets unities, not partless
  ones. Living corporeal substances would do.
- Latta, note to §2: nothing quantitative is simple, so a "compound" of
  partless things is obscure.

**Identity of indiscernibles (§9).** Assumed in the *Monadology*, not argued.
Rutherford takes it to follow from sufficient reason.

**The mill (§17).**

- The usual reading: an early explanatory-gap argument against materialism. It
  is often thought to beg the question (Searle, as Crane reports).
- Crane, following Lodge and Bobro: it is about perception, not consciousness,
  and only draws out that what has parts is no unity, so does not perceive.

**Contingency (§31 to §36).** Two accounts in Leibniz: true in this world and
false in another; and not reducible to an identity in finitely many steps.

- The *lucky proof* (Adams): a finite analysis may turn up the predicate early.
  The *guaranteed proof* (Maher): each predicate in the concept is reached after
  finitely many steps.
- Hawthorne and Cover: a contingent predicate is the outcome of infinitely many
  inclinations, which no finite part settles.
- Rodriguez-Pereyra and Lodge: nothing is proved until the subject's concept is
  shown consistent, which needs the whole analysis. So every truth about a
  created individual is contingent, "Caesar is Caesar" included.
- Merlo, and Mesrobian, propose other answers (not read).

**Compossibility (§53, "only one of them can be actual").**

- Logical (Mates, Rescher): incompossible concepts contradict each other,
  through relations or mutual expression. It seems to make substances unable to
  exist apart from their world.
- Lawful (Hacking, Cover and O'Leary-Hawthorne): God could create any set but
  only considers lawful ones. Messina and Rutherford object that this does not
  answer Spinoza.
- Messina and Rutherford: God cannot conceive the incompossible together.
- The difficulty is Leibniz's own (GP VII 194, quoted by Messina and
  Rutherford): it is unknown whence incompossibility arises, "since all purely
  positive terms seem to be compatible with each other".

**God's possibility (§45).** Leibniz's repair of Descartes: what has no limits
and no negation involves no contradiction.

**The best (§53 to §55).** It needs a unique best world. Leibniz argues
backwards: something was created, so there is one, since with no best or a tie
there would be no reason to choose. Adams (1972) disputes that a perfectly good
being must choose the best.

## Already known, and not to be claimed

- Descartes's argument needs God's possibility (Leibniz).
- Lucky and guaranteed proof; the clash between complete concepts and
  contingency; the puzzle of compossibility with positive terms.
- The PSR threatens necessitarianism.
- No best world would leave God without a reason (Leibniz himself).
- Infinite descent of parts blocks a naive argument for simples (Levey,
  Rutherford, Kant's second Antinomy as Latta notes).

## Earlier formalisations

- Bentert, Benzmüller, Streit and Woltzenlogel Paleo,
  [*Analysis of an Ontological Proof Proposed by Leibniz*](http://page.mi.fu-berlin.de/cbenzmueller/papers/B16.pdf):
  the 1678 argument in Leibniz's algebra of concepts, in Isabelle/HOL. It goes
  through for a being from whose essence existence follows, and then needs no
  separate proof of possibility; it fails for a "necessary being".
- Alama, Oppenheimer and Zalta, "Automating Leibniz's Theory of Concepts",
  CADE-25 (2015); Zalta, "A (Leibnizian) theory of concepts" (2000).
- Lenzen's reconstructions of the logic (1990) and of the ontological proof.

No machine-checked version of the *Monadology* as a whole was found. A few
searches are weak evidence.

## What the primary texts add

Passages from the English translations are quoted as translated. French quoted
from Gerhardt's edition is as in the Wikisource copies or its scans.

**Contingency does not rest only on infinite analysis.** *Discourse* §13, the
letters to Arnauld, *Theodicy* §44 to §53, §234 and §367, and the fifth paper to
Clarke (§4 to §9) do not use it. What happens is certain but not necessary,
because it follows only given God's free choice of the best, and its opposite
implies no contradiction in itself. The lucky proof troubles the analysis
account, not this one.

**Why the choice is not necessary** (*Theodicy* §201, §234; Clarke V, §9): other
worlds are possible in themselves; God's necessity is moral. §201 says that with
a metaphysical necessity God "would produce all possibles or nothing", and that
since not all possibles are compatible "in one sequence of universe", not all
can be produced.

**Where incompatibility could come from** (to Arnauld, May and July 1686): a
possible individual's concept contains the possible free decrees, the laws, of
its world. This supports reading incompossibility through laws inside the
concepts (Wilson's hybrid), not through positive attributes alone.

**A law alone excludes nothing** (*Discourse* §6): through any points jotted
down at random there passes a line with a constant formula. So "lawful" must
mean more than "conforms to some rule"; what is asked for is the simplest rules
with the richest effects.

**Sufficient reason from containment** ("Primae veritates", Couturat p. 519;
to Arnauld, July 1686): in every truth the predicate is in the subject, so a
truth without a reason would be one not provable a priori.

**Indiscernibles** (Clarke III, §5; IV, §3 to §6 and §13): to suppose two
indiscernible things is to suppose one thing under two names, and to move the
whole universe in a line changes nothing. This is a symmetry argument.

**The world apart** (*Discourse* §14): what happens to a substance would still
happen to it "even if all that which is outside of me were destroyed, save only
that God and myself were left".

**The best** (*Theodicy* §8, §10, §196, §416): with no best among possible worlds
God would have produced none; that ours is best is to be judged *ab effectu*,
from its having been chosen; the pyramid of worlds has a top and no base.

**Contingency in the logic** (*Generales Inquisitiones*, 1686, Latin, Couturat,
paraphrased). A contingent truth needs an analysis continued to infinity (§61).
A proposition is shown true when the difference between the terms that should
coincide becomes less than any given one (§66); a contingent one approaches
identity and never reaches it (§134). Leibniz objects to himself that we can
prove things about asymptotes, so why not contingent truths, and answers that
the likeness is not complete: the progression may never show enough for
certainty (§136). An existential proposition is true and not necessary (§74).
Whether the secondary literature discusses the criterion of §66 was not searched.

**Possible parts do not make a possible whole** (*Generales Inquisitiones* §68,
§69). To define A as EFG it is not enough that E, F and G are each possible:
they must be compatible, and where they are not conceived through themselves we
learn that from finding them in one subject. God judges possibility from his own
intellect alone (§70). The existent is what is compatible with the most (§73).

**Indiscernibles are excluded by wisdom, not by logic** (Clarke V, §21, §25,
§26). Two indiscernibles would have God act without reason. It is not
"absolutely impossible" to suppose them, and if two existed they would be two.
This sits uneasily with Clarke IV, §6, where to suppose them is to suppose one
thing under two names. So the premise is to be stated as holding of the created
world, not of every model.

**Sufficient reason is also defended by its record** (Clarke V, §125 to §130):
no uncontested counterexample has been produced, it has succeeded wherever
applied, and whoever rejects it is, like Epicurus, led to reject contradiction.

**No symmetrical universe** (*Theodicy* §49). Against Buridan's ass: no plane
divides the universe, or the animal's viscera, into two alike halves, so a
perfectly balanced case cannot arise. This is Leibniz asserting that the world
has no such symmetry.

**Units are not parts** (to De Volder, 30 June 1704, Latin, GP II, read from a
rough scan and paraphrased). What can be divided into actually existing things
is an aggregate, with only borrowed reality, so there are indivisible unities.
But matter is not composed of them; it results from them, and its division never
reaches a least part. In things there is nothing but simple substances with
perception and appetite. So the theorem that simples follow if division ends is
not Leibniz's route: his premise is that borrowed reality ends in something,
while division does not end. Those are two different relations, and the
formalisation should keep them apart.

**Other sections of the *Theodicy* bearing on the planned results:** all things
are connected (§9); certain is not necessary (§36, §37, §52); eternal truths do
not depend on will (§182 to §187); there is always a better creature but not a
better universe (§195); a part best by itself may not suit the best whole
(§214); the present is big with the future and the whole universe can be seen in
each part (§360); every simple substance is the true cause of its own actions
and its perceptions express the universe (§400, §403).

**Two modal propositions** (GP IV 405–406, French, a letter on the Cartesian
demonstration, read from a scan). "If the necessary being is possible, it
exists", drawn from its definition as what exists by its essence. And "if the
necessary being is not, there is no possible being", since beings by another are
only through the being by itself. The second gets possibility from the existence
of anything possible, without asking whether the perfections are compatible.

**The logic it needs.** Adams holds that Leibniz establishes existence if
possibility, and presumes possibility; Pruss, that the Brouwer axiom (B) is
enough, without S5. Both from a search summary only:
[Pruss](http://alexanderpruss.blogspot.com/2013/04/adams-ontological-argument.html).

**Expression** (to Arnauld, 9 October 1687, GP II 112, French). One thing
expresses another when there is a constant and ruled relation between what can
be said of each, as a projection in perspective expresses its ground plan. Every
substance receives a change proportional to the least change in the universe;
the effect of a motion is lessened with distance. The first bears on §63 and
§65, the second on §61.

## How much was read

In translation unless marked. Scans of French and Latin are often rough.

| Source | Read |
|---|---|
| *Monadology* | all 90 sections, in Latta's English and in French ([Gerhardt's text](https://fr.wikisource.org/wiki/Monadologie_(%C3%89dition_Gerhardt,_1885))) |
| Latta's notes | those to §1 to §16 |
| *Principles of Nature and of Grace*, tr. Latta | §7 to §10 and §13 |
| "On the Ultimate Origination of Things", tr. Latta | part |
| *Discourse on Metaphysics*, tr. [Montgomery](https://archive.org/details/discourseonmetap01leib) | §1 to §32 (§20's quotation from Plato is not supplied there) |
| Correspondence on Arnauld, same volume | letters II to VI, IX, XVI, part of XVII, and part of the "Remarks"; not the rest |
| *Theodicy*, in French ([Janet's text](https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e)) | the sections cited in the margins of the *Monadology* and a few others, not the rest; of a long section only the start and the end |
| Leibniz to Clarke, [1717 printing](https://archive.org/details/b30520022), French and English | II §1 and §2; III §1 to §5; IV §1 to §14; V §1 to §10, §18 to §30 and §124 to §130; part of Clarke's fifth reply |
| "Primae veritates", Latin, in [Couturat](https://archive.org/details/opusculesetfrag00bibgoog) | the first two pages and a half |
| *Generales Inquisitiones*, Latin, same volume | §57 to §74 and §130 to §136 |
| "Origo veritatum contingentium", Latin, same volume | the first two pages |
| Letter on the Cartesian demonstration, French, GP IV 405–406 | the passage, from a scan |
| Letter to Arnauld, 9 October 1687, French, GP II | the passage on expression |
| Letter to De Volder, 30 June 1704, Latin, [GP II](https://archive.org/details/diephilosophisch0002leib) | the letter, from a rough scan |
| [SEP, Leibniz's modal metaphysics](https://plato.stanford.edu/entries/leibniz-modal/) | all |
| [SEP, sufficient reason](https://plato.stanford.edu/entries/sufficient-reason/) | §3 as far as the start of §3.3 |
| SEP, [mind](https://plato.stanford.edu/entries/leibniz-mind/), [evil](https://plato.stanford.edu/entries/leibniz-evil/), [ontological arguments](https://plato.stanford.edu/entries/ontological-arguments/) | passages found by search |
| D. Rutherford, ["Monads"](https://pages.ucsd.edu/faculty/rutherford/papers/Monads.pdf) | the first two sections and part of the third |
| J. Messina and D. Rutherford, ["Leibniz on Compossibility"](https://pages.ucsd.edu/faculty/rutherford/papers/LeibnizCompossibility.pdf) | §I to §III and the start of §IV |
| G. Rodriguez-Pereyra and P. Lodge, ["Infinite Analysis, Lucky Proof, and Guaranteed Proof"](https://users.ox.ac.uk/~mans1095/lucky_proof.pdf) | §I to most of §III |
| T. Crane, ["Leibniz and the Problem of Consciousness"](https://www.timcrane.com/uploads/2/5/2/4/25243881/leibniz_on_consciousness.pdf) | all |
| Bentert and others, as above | all |

**From a search summary or abstract only:** Alama, Oppenheimer and Zalta; Merlo;
Mesrobian.

**At second hand, from the sources above:** Adams, Levey, Maher, Hawthorne and
Cover, Mates, Rescher, Hacking, Russell, Wilson, Lenzen, Lodge and Bobro.

**Also read in full:** “On the ultimate origination of things” (1697) in Jonathan Bennett's translation ([earlymoderntexts.com](https://www.earlymoderntexts.com/assets/pdfs/leibniz1697b.pdf); the Latin was not consulted), the shortest statement of the argument from the series and of the best world by the greatest amount of essence.

**Not read:** most of the *Theodicy*; the rest of the Arnauld and Clarke
correspondence; "On Contingency" and "On Freedom" (texts on infinite analysis,
known here through the SEP and Rodriguez-Pereyra and Lodge); the other letters
to De Volder and those to Des Bosses; Adams (1994); Mates (1986); Rutherford
(1995).

## Results and their standing

The list is in `site/leibniz/findings.json`. "Known" is marked where a source
above makes the point. The rest were not searched for and none is claimed as new:
units that no division reaches (§2), twins under mirroring (§9 with §56), the
series of contingents (§37), feeling without reading (§61), conservation and the
soul (§80).
