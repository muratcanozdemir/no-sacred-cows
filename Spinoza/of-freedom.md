# Of human freedom: Part V

Elwes translation (Project Gutenberg 3800), with Lean 4 proofs in
`Spinoza/Freedom.lean`. Every result is about these formalisations. Prior work:
`literature.md`.

All 42 propositions have a theorem `E5.pN`. As in Part IV, most check that the
demonstration goes through once its steps are stated. In 1, 3 corollary, 6, 8
and 36 the hypothesis says nearly what the conclusion says.

| P | What was found | Theorem |
|---|---|---|
| 3 | needs the idea of a passion to be the passion (II, P21) | `E5.p3`, `E5.p3_needs_identity` |
| 4 | gives a clear conception of something in each state, as the note allows ("in part") | `E5.p4`, `E5.p4_not_of_the_whole` |
| 6 | less subject only compared with conceiving simply (P5), so it sits with IV, P11; the less feeling per thing runs through III, P48 | `E5.p6_only_against_simple` |
| 17, 35 | if God's intellectual love is love as III defines it, the two clash | `E5.p35_against_p17` |
| 23 | the eternal idea in God must belong to the mind | `E5.p23`, `E5.p23_needs_belonging` |
| 33 | I, A3 alone does not pass eternity from cause to effect; I, P21-P22 may | `E5.p33`, `E5.p33_needs_inheritance` |

The eternity of the mind is modelled by a predicate with no theory of eternity
behind it, so nothing here decides between the readings of P23. The preface and
axioms are not formalised; the axioms enter as hypotheses.

The clash at P35 is avoided if "intellectual love" is a different thing from the
affect, and the note to P33 says it lacks the transition that defines pleasure.
The difficulty is known (see `literature.md`).
