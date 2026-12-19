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
| 4 | the reductio needs a step from "follows from God as affected by the idea of this person" to the absolute nature of an attribute, which I, P21 requires | `E4.p4`, `E4.p4_needs_bridge` |
| 9 to 13 | follow if intensity is what asserts existence less what excludes it | `E4.p9` to `E4.p13` |
| 18 | fits III, P37, which only makes each desire grow with its affect | `E4.p18`, `E4.p18_with_monotone_p37` |
| 31 | the demonstration argues from III, P6 that what agrees is not indifferent; that step is a hypothesis here | `E4.p31`, `E4.p31c` |
| 35 | "good for human nature, hence for each man" fails for a good only one can have | `E4.p35`, `E4.p35_needs_common_good` |
| 67 | death must be thought of only through fear | `E4.p67` |
| 68 | by P4 no one is born free, so of actual men it is empty (Spinoza's note says as much) | `E4.p68`, `E4.p68_vacuous` |
| 72 | the universal rule "break faith only to escape death" leaves common laws possible | `E4.p72`, `E4.p72_narrow_rule` |

The preface, definitions and appendix are not propositions and are not
formalised. Good and evil are taken as the demonstrations use them, without a
theory of the "model of human nature".

On P35, Spinoza's answer is that the highest good is not rivalrous (P36), so the
countermodel shows what P36 is doing rather than refuting P35. The difficulty at
P72 is well known; Garrett's solution was read only as reported. The countermodel meets the argument as written; defences of it were not read.

## P4 in detail

The demonstration is a reductio. Suppose a person could undergo only changes of
which they are the adequate cause.

| Step | Cited | In `E4.p4` |
|---|---|---|
| Then they cannot die | III, P4 | proved (`p4_undying`), if death is a change |
| What keeps them alive is their own power or Nature's | not argued | `either` |
| Not their own, which is surpassed | P3, so the axiom | `p3`, `ax` |
| So it follows from God as affected by the person's idea | I, P16 | `fromGodAsMan` |
| So the person is infinite | I, P21 | `bridge`, then `i21` |
| But their power is a finite part of God's | I, P24 cor., P34; III, P7 | `part` |

**The weak step** is the fifth. I, P21 is about what follows from the *absolute*
nature of an attribute. The demonstration has only reached what follows from God
as affected by the idea of a particular person, which is the route of I, P28,
where finite things come from and where I, P21 does not apply. As a general rule
the missing step would leave no finite things (`p4_bridge_too_general`).

**A repair** not found in the text as cited: the demonstration says that the whole
order of nature must be deducible from God as affected by this person's idea. One
could hold that whatever entails the whole order is itself infinite. That would be
a new premise, special to this case, in place of I, P21.

**Why the long way round.** The axiom says only that something *can* destroy a
person. Nature might be so ordered that nothing ever does (`p4_shielded`,
`p4_needs_action`). Spinoza sees this and names it: the order of nature might
protect the person. The appeal to God is meant to rule that out.

A second premise is unargued: that "infinite" in I, P21 is what a finite *power*
excludes. P21 concludes to eternal existence as much as to magnitude.

Whether any of this is new is not known. Bennett objects to P4 on other grounds
(see `literature.md`), and Bennett's book was not read.
