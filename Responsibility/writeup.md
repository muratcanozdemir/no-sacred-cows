# Responsibility

The question and the sources are in `literature.md`. Who is owed something is
the subject of the consciousness unit. This one asks who can be blamed, and
whether the two answers come apart. Blame attaches to an act, so knowledge and
control are facts about the time of acting. Every such fact is a stipulation.

## Many hands (`Hands.lean`, `Examples.lean`, `Sharpness.lean`)

Braham and van Hees: in a game with three or more outcomes, suppose no feature
of an outcome is ever without someone responsible for it (completeness), and all
who are responsible are responsible for the same features (uniformity). Given
their regularity assumption on beliefs, some player can then force any outcome.
So outside dictatorship there is either a void or a fragmentation.

- The theorem holds as stated (`dictatorial`). Probabilities enter only through
  which strategies are best and worst at avoiding a set of outcomes.
- The regularity assumption is printed in one direction: a strategy with the
  least avoidance potential for A has the most for the complement of A. That
  direction is enough. The printed proof of Lemma 3 also uses the converse, so
  an author who meant an equivalence has no gap, and one who meant the sentence
  as written gets the theorem by another route.
- The premises can all hold: a game with one player and three outcomes
  satisfies them (`Chooser.premises`).
- Three outcomes are needed. With two, the game in which the outcome is “yes”
  only if both say yes satisfies completeness, uniformity and regularity, with
  each player believing the other will do as they do, and no one dictates
  (`two_outcomes`).
- Whether regularity can be dropped is open. A game exists with a choice of
  best and worst strategies that is complete, uniform, irregular and not
  dictatorial (`needs_regularity`), but it is not shown that any probabilities
  give that choice. So the assumption does real work in the abstract form, and
  may or may not in theirs. A game in which some beliefs give the choice, or a
  proof that none can, would settle it.

## Legal and philosophical tests of capacity (`Capacity.lean`)

Six tests of when a person is not to be blamed, as conditions on one set of
facts: Aristotle on ignorance, M’Naghten, the Kansas rule, the German §20, the
Rome Statute art. 31(1)(a)–(b) and the Model Penal Code §4.01. Each is cut down
to knowledge, control and their causes.

| Assumed | Within (everyone the first excuses, the second does) |
|---|---|
| nothing | German in Rome and Model Code |
| knowing is having the capacity to know | also M’Naghten in Rome |
| that, and nature is known before wrong | also M’Naghten in German and in Model Code |
| those two, and no blameless intoxication | also Rome in German and in Model Code |
| not knowing what one does removes intent | Aristotle in Kansas, besides the first row |

So the common picture of a ladder (knowledge, then knowledge or control, then a
lower threshold) holds only with two premises that the texts do not state
together. The first identifies what M’Naghten asks (what was known) with what
the others ask (what could be appreciated); someone who could have known and did
not is excused by one and not by the others (`knowing_is_not_capacity`). The
second is the holding in *Clark v. Arizona* (`clark`). M’Naghten is not within
the Kansas rule even when ignorance removes intent: the man who kills because he
believes a dog ordered it has the intent (`dog`).

Left out: Aristotle’s conditions on regret and compulsion, the Model Penal
Code’s rules on intoxication, and the German offence of getting drunk.

## Two regresses (`Tracing.lean`)

The argument from ignorance (Zimmerman, Rosen) and G. Strawson’s basic argument
are instances of one lemma: if blame for an act is sent back to an earlier one,
unless the act is of a kind where blame can start, and there is a first act,
then blame goes back to such a start. The first argument takes the starting
acts to be those done knowing them wrong. The second takes there to be none, and
concludes that no one is to blame. Both need the first act
(`needs_a_first_act`), and if there is even one kind of act where blame can
start, someone can be to blame (`one_start_is_enough`). We claim nothing new for the likeness.

## Who can be blamed and who is owed (`Joined.lean`)

To the theories and principles of the consciousness unit are added four premises
about accountability for an act: agency with knowledge and control suffices
(List); they are necessary; awareness is necessary (Levy), read as having a
global workspace; being able to suffer is necessary (Sparrow).

A being that is accountable and owed nothing is ruled out in exactly three ways
(`none_accountable_unowed_iff`):

1. agency is enough for status, and accountability needs an agent;
2. accountability needs the ability to suffer, and experience or felt experience
   is enough for status;
3. on the workspace theory, accountability needs awareness and experience is
   enough for status.

On every other combination some being can be blamed and is owed nothing. The
converse, a being owed something and not accountable for what it did unknowingly,
is never ruled out (`owed_not_accountable`). That there can be accountable
agents without moral significance of their own is List’s statement, and Sparrow
denies it; what is added is the list of premises that decide between them.

## Limits

- A verdict says what follows from premises, not which premises are true.
- Degrees of responsibility and blame (Chockler and Halpern), control as a
  counterfactual property (Fischer and Ravizza), group agents and the
  “responsibility gap” for machines are surveyed and not formalised.
- Aristotle was read in English only. The published version of Braham and van
  Hees was not read; the statements above are about the preprint.
- Not reviewed by a scholar of responsibility or law.
