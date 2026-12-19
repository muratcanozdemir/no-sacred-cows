# Of the emotions: Part III

Elwes translation (Project Gutenberg 3800), with Lean 4 proofs in `Spinoza/`.
Every result is about these formalisations. Prior work: `literature.md`.

| P | Status | Note or theorem |
|---|---|---|
| 1 | follows, given one idea to each effect | `e3p1` |
| 2 | instance of II, P6 | `p6` |
| 3 | "passive only from inadequate ideas" needs one idea to each effect | `e3p3_passive`, `e3p3_needs_one_source` |
| 4 | does not follow from the definition holding of the thing now | `candle_affirms_and_ends`, `p4_of_invariant` |
| 5 | follows if what a part destroys, the whole destroys | `e3p5` |
| 6 | active reading does not follow from P4; inertial reading is P4 | `E3.p6`, `p6_not_from_p4`, `Persists` |
| 7 | taken as the demonstration has it | `E3.p7` |
| 8 | under the inertial reading, the same statement as P6 | `E3.p8` |
| 9 | from P7 and II, P23 | `E3.p9` |
| 10 | instance of P5 | `E3.p10` |
| 11 | follows from the proportion of powers stated in II, P13, note; parallel causes alone would not give it | `E3.p11`, `p11_needs_power_preserved` |
| 12, 13 | need more than persisting | `E3.p12`, `E3.p13`, `p12_needs_more` |

## What stands out

1. **P4.** "The definition does not negate the thing" is about what is true of
   it together. Self-destruction is one state leading to another. Requiring the
   definition to go on holding closes the gap (`p4_of_invariant`), but that is
   most of what was to be shown.
2. **P6.** A thing that does nothing never harms itself (`p6_not_from_p4`).
   Reading "endeavour" as inertia saves P6 by making it P4 again, and then
   P12 and P13, which have the mind seek *more* power, are not reached.
3. **P3.** A joint effect of an adequate and an inadequate idea is passive but
   depends on both.
4. **P1.** The demonstration needs the mind to have some adequate ideas. By
   `no_adequate` (Part II) they cannot be ideas of particular things in a finite
   mind, so this rests on the common notions.

None of the objections to P4, P6 or P12 is new. See `literature.md`.

## Propositions 14 to 59

Theorems are in `Emotions.lean`, one or more for each proposition. Most
demonstrations are short chains of earlier results, and the Lean is
correspondingly short: it checks that the cited premises suffice once stated, not
that they are true. Where a proportion is concluded (21, 34, 37, 53) it is
essentially assumed.

| P | What it takes | Theorem |
|---|---|---|
| 14-16 | follow from II, P18, once "accidental cause" is read as association | `E3.p14`, `E3.p15`, `E3.p16` |
| 17 | follows; love and hate share a subject through different parts (note), so they are not contraries in the sense of P5 | `E3.p17`, `E3.p17_against_p5` |
| 18 | assumes the affect depends on the image and not on tense | `E3.p18` |
| 19, 20 | the demonstration's steps are taken as premises | `E3.p19`, `E3.p20` |
| 21 | the proportion of the two affects is assumed, and is needed | `E3.p21`, `E3.p21_needs_degree` |
| 22-26 | follow as short chains | `E3.p22` to `E3.p26` |
| 27 | assumes that representing a like body's affect is having one | `E3.p27`, `E3.p27_needs_imitation` |
| 27 corollaries | II needs contrary affects to exclude each other | `E3.p27c1` to `E3.p27c3` |
| 28 | the step from imagining to acting comes from the equality of mind's and body's endeavour | `E3.p28`, `E3.p28_needs_action` |
| 29, 30, 32 | follow as short chains | `E3.p29`, `E3.p30`, `E3.p32` |
| 31 | needs the two loves to add | `E3.p31`, `E3.p31_needs_addition`, `E3.p31c` |
| 33-39 | follow as chains; proportions assumed (34, 37) | `E3.p33` to `E3.p39` |
| 40, 41 | the pain is imitated and the hypothesis supplies its object | `E3.p40_by_hypothesis`, `E3.p41` |
| 42-46 | follow as short chains | `E3.p42` to `E3.p46` |
| 47 | the first proof covers only things like us; the note's second proof does not need that | `E3.p47`, `E3.p47_by_memory` |
| 48-55 | follow as short chains or sums | `E3.p48` to `E3.p55c` |
| 56, 57 | 57 holds only with the object held fixed, since by 56 affects differ with objects | `E3.p56`, `E3.p57`, `E3.p57_needs_same_object` |
| 58, 59 | follow from the premises the demonstrations cite | `E3.p58`, `E3.p59` |

The definitions of the affects and the general definition are not propositions
and are not formalised.
