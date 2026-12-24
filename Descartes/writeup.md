# Doubt and its way out: what a proof checker asks of Descartes

## The question

What has to be assumed to get from doubting everything to a God, a world and a
mind distinct from its body? I wrote the arguments of the six *Meditations* in
Lean, a language whose proofs are checked by machine.

This does not show whether Descartes is right. It shows what has to be assumed
for a conclusion to follow, in one translation of one translation of his words.
The division into 74 arguments is mine. With the paragraphs listed as carrying
none, it accounts for all 124, and each argument quotes the text it stands on.

## How to read a result

- **A proof** shows that a conclusion follows from the stated premises.
- **A countermodel** is a small made-up situation where the premises hold and the
  conclusion fails. It shows that the conclusion does not follow from *those*
  premises.
- Neither says anything about premises left out, or badly translated.

Many theorems are very short. A short proof means that once the premise is
written down there is little left to do; the content is in the premise.

## Where it turns

- **The first certainty** (`D2.a2_needs_presupposition`). "I think, so I am" needs
  that what thinks exists. The thoughts do not report whether one subject has
  them all (`D2.a7_not_recoverable`).
- **The rule of truth** (`D3.a1_needs_only_ground`). It follows from the first
  certainty only if clarity is the whole ground of that certainty.
- **The circle** (`Circle.needs_a_start`, `Circle.any_one`). Nothing comes of
  three certainties each resting on the next; one certain on its own gives all.
- **An unknown faculty** (`D3.a18_refutes_transparency`). The proof that I am not
  my own preserver needs that nothing in me escapes me. Earlier and later
  Descartes allows that something may. His limit in the Fourth Replies, to
  powers I set myself to use, does not reach a faculty working without my will.
- **The second proof** (`D5.a4_needs_restriction`). If every nature that includes
  existence is had, anything is. His route to Caterus through God's power
  (`D5.a3_by_power`) needs that God is possible.
- **One mind or a relay** (`Minds.relay_says_the_same`). Subjects handing on a
  memory, one after another, say exactly what a single lasting subject says.
- **Powers unthought** (`Minds.some_power_unthought`). However thoughts get their
  contents, some power of the mind is the content of no thought.
- **Better known** (`D2.a13_by_attributes`). The mind is better known than a
  body if knowing more attributes is knowing better, which is Descartes's own
  measure.
- **Conceiving apart** (`Minds.conceivable_both_ways`). Two ideas with different
  appearances can be conceived apart whether or not they are of one thing.
- **Dreams** (`Minds.dream_passes`). A dreamer with no world can have any waking
  life's experiences for ever.
- **Existence and imperfection** (`Obj5.nonexistent_not_imperfect`). On Gassendi's
  objection that what does not exist is neither perfect nor imperfect, the
  supremely perfect read as imperfect in no respect need not exist; and listing
  properties of a nature needs that they are compatible
  (`Obj5.listing_properties_needs_compatibility`).
- **The nerves** (`D6.a15`, `D6.a15_best`). One signal for two causes: no reading
  is right for both, and the usual cause is the best reading. This needs nothing
  added.

## What was known

Nearly all of the main difficulties are old; `literature.md` says whose. What
this adds is the premises gathered argument by argument, with a model for each
showing that it is needed.

## Limits

Descartes answers many of these in the Objections and Replies; his
Replies to the first six sets were read, in Haldane and Ross, with the
objections, Gassendi's on the fifth Meditation only, but not divided into arguments, and of the seventh
set only the basket of apples. The translation is Veitch's; the Latin was
spot-checked and the French not read.
The models are small. Those named above are built from how something behaves or
from counting. Many of the others only show that a premise does not follow by
logic: they pick predicates that differ. Where an argument turns on what "clear
and distinct" is, the formalisation leaves it as an unexplained predicate.
