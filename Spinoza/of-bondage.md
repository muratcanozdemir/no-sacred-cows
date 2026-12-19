# Of human bondage: Part IV

Elwes translation (Project Gutenberg 3800), with Lean 4 proofs in
`Spinoza/Bondage.lean`. Every result is about these formalisations. Prior work:
`literature.md`.

All 73 propositions have a theorem `E4.pN`. That does not mean all are proved
from earlier ones. Three kinds:

1. **The demonstration checks out as a chain** once its steps are stated. Most.
2. **The hypotheses say nearly what the conclusion says.** 26, 45 corollaries,
   48, 59: the theorem follows the cited steps, and checks little beyond their
   order.
3. **Something further is needed, or the step fails.** Below.

| P | What was found | Theorem |
|---|---|---|
| 1 | the translation cites IV, P3 where the step is III, P4 | `E4.p1` |
| 3 | a stronger thing for every thing does not make man "infinitely surpassed" | `E4.p3`, `E4.p3_needs_unbounded` |
| 4 | formalised only by a shortcut from the axiom; Spinoza's reductio through God's power is not | `E4.p4`, `E4.p4_needs_action` |
| 9 to 13 | follow if intensity is what asserts existence less what excludes it | `E4.p9` to `E4.p13` |
| 18 | fits III, P37, which only makes each desire grow with its affect | `E4.p18`, `E4.p18_with_monotone_p37` |
| 31 | the demonstration argues from III, P6 that what agrees is not indifferent; that step is a hypothesis here | `E4.p31`, `E4.p31c` |
| 35 | "good for human nature, hence for each man" fails for a good only one can have | `E4.p35`, `E4.p35_needs_common_good` |
| 58 | honour from reason needs the agent to believe the praise is given, which the cited texts do not supply | `E4.p58`, `E4.p58_needs_belief` |
| 67 | death must be thought of only through fear | `E4.p67` |
| 68 | by P4 no one is born free, so of actual men it is empty (Spinoza's note says as much) | `E4.p68`, `E4.p68_vacuous` |
| 72 | the universal rule "break faith only to escape death" leaves common laws possible | `E4.p72`, `E4.p72_narrow_rule` |

The preface, definitions and appendix are not propositions and are not
formalised. Good and evil are taken as the demonstrations use them, without a
theory of the "model of human nature".

On P35, Spinoza's answer is that the highest good is not rivalrous (P36), so the
countermodel shows what P36 is doing rather than refuting P35. The difficulty at
P72 is well known; Garrett's solution was read only as reported. The countermodel meets the argument as written; defences of it were not read.
