# Of God: what a proof checker asks of Spinoza

## The question

Spinoza wrote the *Ethics* "in geometrical order": definitions, axioms,
propositions, demonstrations. That invites a test. Write the definitions and
axioms in Lean, a language whose proofs are checked by machine, and see what
follows.

The test does not show whether Spinoza is right. It shows what has to be assumed
for a conclusion to follow, in one particular translation of his words. I used
the Elwes translation. Most of this summary is about Part I, "Concerning God",
where the work went deepest. Parts II to V are summarised near the end.

## How to read a result

- **A proof** shows that a conclusion follows from the stated premises.
- **A countermodel** is a small made-up world where the premises hold and the
  conclusion fails. It shows that the conclusion does not follow from *those*
  premises.
- Neither says anything about premises that were left out, or mistranslated.

## Proposition 5: one substance per attribute

Everything later leans on P5: "There cannot exist in the universe two or more
substances having the same nature or attribute."

The demonstration says that distinct substances must differ in their attributes
or their modifications, sets the modifications aside, and concludes that "it
will be granted that there cannot be more than one with an identical attribute".

It need not be granted. Take one substance with attributes A and B, and another
with B and C. They differ, and they share B. This is the objection associated
with Leibniz, and Lean confirms it (`leibniz_refutes_p5`).

Three repairs:

| Added premise | Result |
|---|---|
| A substance has only one attribute | gives P5, but rules out a God with many |
| Substances sharing one attribute share all | equivalent to P5, so it assumes the conclusion |
| God exists, and no substance's attributes are a proper part of another's | gives P5 and monism |

A fourth route goes through the modes. Suppose each mode is in exactly one
substance, modes of one nature are one mode, and each substance has, in each of
its attributes, the mode that follows from it absolutely (P21). Then substances
sharing an attribute share that mode, so are one (`p5_by_modes`). Each of the
three premises is needed, with a countermodel for each: twins whose modes differ
only in number (`twins_not_pii`), one mode in two substances (`shared_not_home`),
and twins with no modes (`bare_twins_not_immediate`). This is in the spirit of
Garrett's reply as Nakamura reports it. I have not read Garrett's papers, so it
is a reconstruction and not his argument. P21 is stated of God's attributes; for
a rival substance it has to be assumed.

The third is the interesting one. God has every attribute, so every other
substance's attributes are part of God's. Forbid proper parts and nothing can be
distinct from God (`monism_of_god`). The price is that God's existence must come
first, and the new premise needs support in the text that I have not found.

## Monism

With God's existence and P5, P14 follows: there is no substance besides God
(`p14`), provided every substance has some attribute. P15, that whatever is, is
in God, then follows if everything is a substance or a mode of one (`p15`).

God's existence itself is a premise here. The universal premises are all true in
an empty world (`void_godless`). That is weaker than it sounds. Spinoza argues
from essence to existence (P7, P11), and my translation has no way to express
that step: it only talks about things that already exist. So this project has
**not** tested the argument for God's existence.

It did turn up one constraint on such an argument. If every possible substance
exists, then a substance with only attribute A exists beside God, who also has A,
and P5 fails (`plenitude_refutes_p5`). Whatever brings God into existence must
not bring God's smaller rivals with it.

## What follows from God

P16 says that from the divine nature "must follow an infinite number of things
in infinite ways". This is where the formalisation gives least.

- The premises used for God do not settle which modes exist. A world containing
  only God satisfies them, and so does a world with God and a mode
  (`modes_still_not_fixed`).
- P21 says that what follows from God's absolute nature is infinite. If
  everything follows from God by derivations that come to an end, nothing finite
  exists (`no_finite_things`). If each finite thing depends on another without
  end, as P28 describes, finite things can be accommodated
  (`regress_follows_unending`).
- P33, that things could not have been otherwise, follows if God's nature is
  necessary and determines what exists (`p33`). Given the first, the second is
  equivalent to P33. The demonstration argues for the first: a different order
  would need a different divine nature, which by P11 would exist as well, and P14
  allows one God. That works only if P11 is read across worlds, so that a God who
  could exist does (`nature_necessary_from_p11_p14`,
  `p33_demonstration_needs_cross_world_p11`). Read within a world, each world can
  have its own one God.

So necessitarianism is carried by P16, and P16 is taken as given rather than
derived.

## Causing and conceiving

Axiom 4 says that knowledge of an effect "depends on and involves" knowledge of
its cause. I first read this one way: if x causes y, then y is conceived through
x. On that reading P25 does not follow (`p25_needs_converse`), and neither does
half of Part II, P7, that the order of ideas is the order of things
(`axiom4_not_enough`).

Spinoza's proof of P25 looks as if it uses the other direction. Reading the
axiom both ways repairs both results (`parallel_from_converse`, given that ideas
depend on one another only as their objects are conceived) and yields P7 of Part
I from Definition 3 alone (`p7_from_converse`). Many commentators read it so.

John Morrison argues they are wrong: P25 can be rebuilt using instead the premise
that what something inside God causes, God causes. That argument is valid
(`p25_morrison`), though once everything is in God and everything has a cause,
the new premise says as much as the conclusion (`d3_iff_god_causes_all`).

## Parts II to V

Every later proposition now has a theorem too. Read that with care. Most later
demonstrations are short chains of earlier results, and the Lean confirms that
the chain closes once each link is written down as a hypothesis. It does not show
that the links are true, and a few theorems assume nearly what they conclude.

Checking the failures against the literature and against Spinoza's own notes
thinned them out. Several that I first reported were answered in his text: the
turn from being hated to hating (III, P40), joy at an enemy's harm (III, P47),
and the strength of desire (IV, P18).

What remains:

- **Self-destruction and endeavour** (III, P4 and P6). Bennett's objections.
- **Imitation** (III, P27). Representing a feeling is not having it. Also
  Bennett's.
- **The common good** (IV, P35). It rests on a good that is not competed for,
  as Spinoza says himself.
- **Good faith** (IV, P72). The tension with self-preservation is well known. A
  rule of breaking faith only to escape death leaves common laws possible,
  though it may defeat itself in another way.
- **God's love** (V, P35). The clash with V, P17 is known.
- **The eternity of the mind** (V, P23). The mind is given as the idea of the body
  "existing in act, and nothing else" (II, P13), and by II, D2 what belongs to a
  thing's essence is given when the thing is. The idea of the body's essence is
  given at every time and the mind only while the body lasts. So P23 needs the
  idea of the body in act to involve the idea of its essence, which the scholium
  to P23 and II, P8 corollary say (`essence_never_constitutes`,
  `p23_needs_involvement`). P33 needs the cause to be a complete one, and P38
  needs a measure of the part that remains that counts what is understood, not
  ideas (`p33_needs_adequacy`, `p38_needs_a_measure`). Eternity is modelled as
  being given at every time, which stands in for I, D8 and is not it. I did not
  search the literature on these.
- **One small point with no precedent found:** "infinitely surpassed" (IV, P3).
  The search for it was short.

I do not claim that any of this is new.

## What is not new

Spinoza's correspondents pressed him on two of the points below, about causes
that share nothing with their effects (Letters 63-64) and about what follows from
a definition (Letters 82-83).

Proposition 5's failure is Leibniz's and Bennett's point, and Yuki Nakamura had
already checked it in Lean 4 ([arXiv:2605.02331](https://arxiv.org/abs/2605.02331)).
The difficulty about finite things under P16, P21 and P28 is a standard one. See
`Spinoza/literature.md`.

## Open problems

1. **P16.** What in the definition of God makes anything follow? Definition 6
   alone is compatible with nothing following (`definition_alone`). Adding that
   something follows under each attribute, and that no mode belongs to two,
   gives infinitely many modes (`p16_infinitely`). It does not give "all that
   can be conceived" (`infinitely_not_all`), which is what P16 goes on to say.
   Both added premises are mine; "expresses" is still not captured.
2. **Axiom 5.** I read "nothing in common" as "no shared attribute". Asked how
   God's intellect could cause ours while differing from it entirely in essence,
   Spinoza replied that effects generally differ from their causes so (Letter
   64). He did not say there what they share.
3. **Existence.** The step from essence to existence needs a language of
   possible and necessary things.

## Limits

- All 36 propositions of Part I are now addressed, but several only in part and
  some only by showing what would have to be added. The Appendix is not covered.
- Note I to P8 derives infinity from P7 together with the claim that finitude is
  a partial negation. My countermodel (`p8_not_from_p7`) leaves that second claim
  out, so it does not refute the note.
- Results that say a premise is "equivalent to the conclusion" depend on how the
  premises were written. Some follow almost immediately.
- The literature surveys were small, and for Part I came after the work. Assume
  other points here may be known too.
- No Spinoza specialist has reviewed the translation into Lean. That is the most
  likely place for a mistake.

## Checking it yourself

With Lean 4.37.1, run `lake build`. The names in `this font` are theorems in
`Spinoza/`. The project declares no axioms of its own and contains no unfinished
proofs. The full proposition-by-proposition table is in `Spinoza/of-god.md`, and
the alternative readings are in `Spinoza/challenges.md`.
