# Of mind: Part II, propositions 1 to 13

Elwes translation (Project Gutenberg 3800), with Lean 4 proofs in `Spinoza/`.
Every result is about these formalisations. Prior work: `literature.md`.

| P | Status | Note or theorem |
|---|---|---|
| 1 | not proved separately | needs a premise placing particular thoughts under an attribute |
| 2 | not proved separately | as P1 |
| 3 | not proved separately | the demonstration takes God's power to think these things and applies I, P35 |
| 4 | not formalised | needs a criterion for counting ideas |
| 5 | instance of P6 | `p6` |
| 6 | needs more than I, P10 | `p6`, `p6_needs_only_own` |
| 7 | Axiom 4 gives one direction; ideas of one attribute's modes do not exhaust Thought | `axiom4_not_enough`, `thought_exceeds` |
| 8 | not formalised | needs formal essences and duration |
| 9 | not formalised | should follow from I, P28 and a two-way P7 |
| 10 | follows from D2 and A1, but A1 clashes with I, P33 on a modal reading | `p10`, `a1_clash`, `d2_collapses` |
| 11 | not formalised | needs priority among modes of thinking |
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
   which uses I, P36 and A5, is not formalised.

## Propositions 14 to 31

| P | Status | Note or theorem |
|---|---|---|
| 14-18 | not formalised | need composite bodies, images and association |
| 19, 23, 26 | not formalised | turn on "perceives through", which I have not modelled |
| 20 | not formalised | instance of P3 |
| 21, 22 | a finite mind with ideas of all its ideas must have repeats | `reflection_repeats` |
| 24, 25, 27, 30, 31 | follow together from P9, no causal loops and a finite mind | `no_adequate` |
| 28, 29 | not formalised | need confusedness |

**Finite minds.** The same premises that give these five propositions give more:
*no* idea of a particular thing is adequate in such a mind (`no_adequate`). So
whatever P38 to P40 save as adequate cannot be ideas of particular things. This
is the known difficulty, not a new one. "Finitely many ideas" is my premise; P15
says only "a great number".

**Ideas of ideas.** The note to P21 goes on to infinity, and also says the idea
of an idea is just the idea considered without its object. Only the second fits
a finite mind.
