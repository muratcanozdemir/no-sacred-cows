# Of mind: Part II

Elwes translation (Project Gutenberg 3800), with Lean 4 proofs in `Spinoza/`.
Every result is about these formalisations. Prior work: `literature.md`.

| P | Status | Note or theorem |
|---|---|---|
| 1 | not proved separately | needs a premise placing particular thoughts under an attribute |
| 2 | not proved separately | as P1 |
| 3 | not proved separately | the demonstration takes God's power to think these things and applies I, P35 |
| 4 | `E2`, steps assumed | needs a criterion for counting ideas |
| 5 | instance of P6 | `p6` |
| 6 | needs more than I, P10 | `p6`, `p6_needs_only_own` |
| 7 | Axiom 4 gives one direction; ideas of one attribute's modes do not exhaust Thought | `axiom4_not_enough`, `thought_exceeds` |
| 8 | `E2`, steps assumed | needs formal essences and duration |
| 9 | `E2`, steps assumed | should follow from I, P28 and a two-way P7 |
| 10 | follows from D2 and A1; A1 clashes with I, P33 on a modal reading, but the note gives a second proof from I, P5 | `p10`, `a1_clash`, `d2_collapses` |
| 11 | `E2`, steps assumed | needs priority among modes of thinking |
| 12 | taken as a premise of P13 | `p13` |
| 13 | first half needs each affection to occur in one thing only | `p13`, `p13_needs_one_subject` |

## What stands out

1. **P6.** P10 of Part I is about attributes being conceived through themselves.
   The demonstration needs that a *mode* involves no attribute but its own.
2. **P7.** If each mode of each attribute has its own idea, the ideas of bodies
   are not all the ideas there are. This is Tschirnhaus's problem, not a new one.
3. **A1 and necessitarianism.** "This or that man does or does not exist" must be
   about what a man's essence settles, not about other possible worlds. P24 of
   Part I needs the same distinction.
4. **P13.** A body's affections are also affections of anything it is part of,
   unless something rules that out. The second half of P13 ("and nothing else"),
   which uses I, P36 and A5, is not formalised. The note after each row's
   "needs" says what a fuller formalisation would have to model.

## Propositions 14 to 31

| P | Status | Note or theorem |
|---|---|---|
| 14-18 | `E2`, steps assumed | need composite bodies, images and association |
| 19, 23, 26 | `E2`, steps assumed | turn on "perceives through", which I have not modelled |
| 20 | `E2`, steps assumed | instance of P3 |
| 21, 22 | short proofs from the note to P21 and from P20; a finite mind with ideas of all its ideas must have repeats | `E2.p21`, `E2.p22`, `reflection_repeats` |
| 24, 25, 27, 30, 31 | follow together from P9, no causal loops and a finite mind | `no_adequate` |
| 28, 29 | `E2`, steps assumed | need confusedness |

**Finite minds.** The same premises that give these five propositions give more:
*no* idea of a particular thing is adequate in such a mind (`no_adequate`). So
whatever P38 to P40 save as adequate cannot be ideas of particular things. This
is the known difficulty, not a new one. "Finitely many ideas" is my premise; P15
says only "a great number".

**Ideas of ideas.** The note to P21 goes on to infinity, and also says the idea
of an idea is just the idea considered without its object. Only the second fits
a finite mind.

## Propositions 32 to 49

| P | Status | Note or theorem |
|---|---|---|
| 32-36, 41, 42 | `E2`, steps assumed | turn on truth as agreement and falsity as privation |
| 37 | `E2`, steps assumed | needs essence |
| 38, 39 | hold for an idea that depends on nothing; fail for one caused by ideas of particulars | `p38`, `p38_not_from_particulars` |
| 40 | follows | `p40` |
| 43 | follows if the idea of an idea is that idea; otherwise a finite mind must repeat them | `E2.p43`, `p43_repeats` |
| 44 | instance of I, P29 for true ideas | `E2.p44` |
| 45, 46 | `E2`, steps assumed | need "involves God's essence" |
| 47 | instance of P38, given that the idea depends on nothing | `p38` |
| 48 | instance of P9 for volitions | `E2.p48` |
| 49 | `E2`, steps assumed | the demonstration asserts that the idea cannot be without the affirmation |

**Common notions.** The demonstration of P38 says the idea is adequate in God
insofar as he has the ideas of the body's affections. Those are ideas of
particulars. If the common notion is *caused* by them, it is not adequate in a
finite mind (`p38_not_from_particulars`). So it must be had without being caused
by them, which is how those who call adequate ideas innate read it. This depends
on reading adequacy causally.

## The rest, proposition by proposition

The rows above marked "steps assumed" or "not proved separately" now have a
theorem in `Gaps.lean`, named `E2.pN`: 1-5, 8, 9, 11, 12, 14-20, 23-37, 41, 42,
44-46, 48 and 49, and 21, 22 and 43 have short proofs in `Repairs.lean`. Most take the demonstration's steps as hypotheses. In 16, 19,
20, 23 and 48 they are close to restating it. These need more than that:

| P | What was found | Theorem |
|---|---|---|
| 24, 25, 27, 30, 31 | instances of `no_adequate` | `E2.p24` and following |
| 49 | two things that cannot be conceived apart need not be one | `E2.p49`, `E2.p49_needs_identity` |

Truth, essence and "perceives through" are still bare predicates, so these
theorems say nothing about what those notions are.

**Identity of will and intellect (P49).** The demonstration shows that volition
and idea cannot be or be conceived without each other. That they are one rests on
its last clause, "and is nothing besides", which is a premise of `E2.p49`
(`nothingBesides`).

<!-- Generated by `python3 site/build.py --accounts`; edit site/*.json instead. -->

## Premises, repairs and sources

What was read for each source is in `literature.md`.

| P | Verdict | Premise added, or repair | Source |
|---|---|---|---|
| 1 | needs a premise | Thoughts fall under Thought, ideas are told apart by their objects, and there is one kind of way to know oneself. | none found in what was read |
| 2 | needs a premise | Thoughts fall under Thought, ideas are told apart by their objects, and there is one kind of way to know oneself. | none found in what was read |
| 4 | needs a premise | Thoughts fall under Thought, ideas are told apart by their objects, and there is one kind of way to know oneself. | none found in what was read |
| 5 | needs a premise | A mode involves the concept of no attribute but its own; an attribute is not shared out among substances. | Related but not the same: Descartes, Principia I.53, "cuiusque substantiae unum esse praecipuum attributum" (each substance has one principal attribute). That allows only one each. |
| 6 | needs a premise | A mode involves the concept of no attribute but its own; an attribute is not shared out among substances. | Related but not the same: Descartes, Principia I.53, "cuiusque substantiae unum esse praecipuum attributum" (each substance has one principal attribute). That allows only one each. |
| 7 | fails as written | Resolved at a cost. Read Axiom 4 both ways, as Emendation section 92 suggests. This orders ideas as things; it does not make ideas of one attribute's modes all the ideas there are. | Emendation 92 |
| 13 | needs a premise | An affection of the body perceived by the mind occurs in that body alone. | none found in what was read |
| 19 | needs a premise | Thoughts fall under Thought, ideas are told apart by their objects, and there is one kind of way to know oneself. | none found in what was read |
| 23 | needs a premise | Thoughts fall under Thought, ideas are told apart by their objects, and there is one kind of way to know oneself. | none found in what was read |
| 24 | needs a premise | A mind has finitely many ideas, and causes of particular ideas never loop. | The Ethics, II, P15: the mind is composed of a great number of ideas. Descartes, Principia I.26: being finite, we should not try to settle questions about the infinite. |
| 25 | needs a premise | A mind has finitely many ideas, and causes of particular ideas never loop. | The Ethics, II, P15: the mind is composed of a great number of ideas. Descartes, Principia I.26: being finite, we should not try to settle questions about the infinite. |
| 27 | needs a premise | A mind has finitely many ideas, and causes of particular ideas never loop. | The Ethics, II, P15: the mind is composed of a great number of ideas. Descartes, Principia I.26: being finite, we should not try to settle questions about the infinite. |
| 30 | needs a premise | A mind has finitely many ideas, and causes of particular ideas never loop. | The Ethics, II, P15: the mind is composed of a great number of ideas. Descartes, Principia I.26: being finite, we should not try to settle questions about the infinite. |
| 31 | needs a premise | A mind has finitely many ideas, and causes of particular ideas never loop. | The Ethics, II, P15: the mind is composed of a great number of ideas. Descartes, Principia I.26: being finite, we should not try to settle questions about the infinite. |
| 38 | needs a premise | A common notion is not caused by ideas of particular things. | Descartes, Principia I.49-50, calls eternal truths such as "nothing comes from nothing" common notions, not all perceived by everyone because of prejudice. In I.39 he speaks of common notions that are innate in us ("communes notiones, quae nobis sunt innatae"). |
| 39 | needs a premise | A common notion is not caused by ideas of particular things. | Descartes, Principia I.49-50, calls eternal truths such as "nothing comes from nothing" common notions, not all perceived by everyone because of prejudice. In I.39 he speaks of common notions that are innate in us ("communes notiones, quae nobis sunt innatae"). |
| 47 | needs a premise | A common notion is not caused by ideas of particular things. | Descartes, Principia I.49-50, calls eternal truths such as "nothing comes from nothing" common notions, not all perceived by everyone because of prejudice. In I.39 he speaks of common notions that are innate in us ("communes notiones, quae nobis sunt innatae"). |
| 49 | needs a premise | Things that cannot be or be conceived apart are one. | Descartes, Principles I.60-62, distinguishes real, modal and conceptual distinctness; mutual inseparability rules out only a real one. |
