# The moral law: what a proof checker asks of Kant

## The question

Does the demand that a maxim hold as a universal law settle what is permitted,
and does the *Groundwork* show that we are under it? I wrote the arguments of the
whole book in Lean, a language whose proofs are checked by machine, to see what
each has to assume.

The test does not show whether Kant is right. It shows what has to be assumed
for a conclusion to follow, in one translation of his words into logic. The
division into 74 arguments is mine. With the paragraphs listed as carrying none,
it accounts for all 163, and each argument quotes the text it stands on.

## How to read a result

- **A proof** shows that a conclusion follows from the stated premises.
- **A countermodel** is a small made-up world where the premises hold and the
  conclusion fails. It shows that the conclusion does not follow from *those*
  premises.
- Neither says anything about premises left out, or badly translated.

## The harder proofs

In six places the failure is derived from a model, not put into it.

- **The lying promise** (`Practice.lends_iff`). A lender who cannot tell
  borrowers apart lends while liars are no more than the share
  `gain/(gain+loss)`. The law Kant states covers those in need. If they are few,
  the lender goes on lending and the lie goes on paying. Kant's "no one would
  believe" needs the need to be common or visible.
- **Crowded goods** (`Courts.every_choice_fails`). Where no one place holds
  everyone, every maxim sending all to the same place is self-defeating, though a
  rule sending different people to different places may work.
- **Universal reasons** (`Reasons.four_kinds`). A reason that names no one is had
  toward no one, toward oneself, toward others, or toward all. If each has it
  toward themself, two are left, egoism and concern for all, and universal form
  does not choose.
- **The kingdom** (`Union.parts_refutes_whole`). For any number of laws there is a
  set that can be kept with any one left out and not all together.
- **The three readings** (`Willing.ladder`). Each holds the law against more of
  what is willed, so each condemns all that the one before does. On Kleingeld's
  reading the wish for help can stand in the maxim itself, and no essential end
  has to be brought in (`Willing.egoist`).

- **The exception** (`Standpoints.split_antagonism`). One who makes an exception
  of himself contradicts his will only if law and exception are weighed from one
  standpoint. Kant says that weighed from reason and from an inclined will in
  turn there is "kein Widerspruch, wohl aber ein Widerstand der Neigung" (IV 424):
  a model with two standpoints has no contradiction in either, and they pull
  apart.

Elsewhere many proofs are very short. The work is in seeing which premise each argument
needs. Some countermodels only stipulate two properties that come apart. That
shows logic does not force the conclusion. Whether the case described could
happen is for the reader to judge.

## The verdicts

| Follows | Needs a premise | Restates | Fails as written | Not proved |
|---|---|---|---|---|
| 31 | 22 | 8 | 12 | 1 |

## What the book has to assume

**Which test.** From "conformity to law in general" to one test of maxims there
is a gap. Asking whether the act could still be done under the law, and whether it
would still work, give different answers for the same maxim. Korsgaard and others
have disputed which is meant.

**What a rational will wants.** The arguments for developing talents and helping
others need ends that a rational will cannot give up.

**That something has absolute worth.** The formula of humanity rests on it, and
on rational beings being the only thing that could.

**That thinking freely is acting freely.** The third Section needs it to get out
of the circle.

## What is not claimed

None of the main difficulties is new: the choice between readings of
contradiction, the need to fix the maxim, the teleology behind the suicide case,
coordination cases, the egoist's gap, spontaneity falling short of free will, and
the hard case of killing from hatred are all in the literature surveyed in
`literature.md`. The mathematics of the harder proofs is elementary. Much of the
literature was not read, including O'Neill, Herman and Allison, and no Kant
scholar has reviewed the translation into Lean. The
German was read only at IV 424.
