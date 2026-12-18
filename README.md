# No sacred cows

Philosophical arguments taken apart in Lean 4.

Site: https://muratcanozdemir.github.io/no-sacred-cows/

**Status:** builds with Lean 4.37.1.

Build: `lake build`

## Spinoza, Ethics I, up to P5

| Claim | Where | Assumes |
|---|---|---|
| P1 (weak form), P2 | `p1`, `p2` | D3, D5 |
| P3 (substances only) | `p3` | D3, A4 |
| P5 | `p5` | `AttrDiscernible`, `OneAttribute` |
| P5 fails without `OneAttribute` | `leibniz` | |
| P5 fails without discernibility | `twins` | |
| Both premises are jointly satisfiable | `model` | |
| "Share one, share all" is equivalent to P5 | `shareAll_iff_p5` | `AttrDiscernible` |
| P14: no substance besides God | `p14` | P5, God exists, every substance has an attribute |
| A substance can have infinitely many attributes | `monism` | |

P4 is not proved separately: its content, minus the modes, is taken as the
premise `AttrDiscernible`.

`OneAttribute` is sufficient for P5, not shown to be the only repair. It also
clashes with D6, where God has infinitely many attributes.

"Share one, share all" leaves room for God but, given discernibility, is P5
restated. It cannot serve as an independent reason for P5.

## Combinations

D = `AttrDiscernible`, G = `GodExists`, E = `EveryHasAttr`.

| Premises | P5? | Theorem or model | Catch |
|---|---|---|---|
| D + `OneAttribute` | yes | `p5` | rules out a God with two attributes |
| D + `ShareOneShareAll` | yes | `shareAll_iff_p5` | equivalent to P5 |
| `ConceivedAlone`, `same` unconstrained | yes | `conceivedAlone_iff_p5` | equivalent to P5 |
| D + G + `NoStrictInclusion` | yes, and monism | `p5_of_god`, `monism_of_god` | equivalent to P5 given D, G, E |
| D + `NoStrictInclusion` | no | `leibniz` | |
| D + G + E | no | `rival` | |

## Of God

Text used: Elwes translation, Project Gutenberg 3800.

| Result | Theorem or model |
|---|---|
| A substance has no external cause (P6 corollary), without P5 | `no_external_cause` |
| P7, given that everything has a cause | `p7` |
| P15, given monism and `Exhaustive` | `p15` |
| "Every possible substance exists" contradicts P5 | `plenitude_refutes_p5` |
| The universal premises allow a world with no God | `void_godless` |
| God with every attribute does not fix which modes exist | `modes_not_fixed` |

Monism comes from `monism_of_god` (no P5) or `p14` (with P5). Both take God's
existence as a premise. Most of P8 to P36 is not formalised.

## What follows from God (P16, P21, P28)

| Result | Theorem |
|---|---|
| If everything follows from God without infinite regress, P21 leaves nothing finite | `no_finite_things` |
| P21 and P28's regress hold together | `regress_p21`, `regress_p28` |
| In that world no finite thing follows from God | `regress_not_follows` |
| With unending derivations, they all do | `regress_follows_unending` |

So it turns on whether "follows" requires a derivation that bottoms out.

## Indivisibility (I, P12 and P13)

| Result | Theorem |
|---|---|
| If a whole is conceived through its parts, D3 alone makes substance indivisible | `indivisible_short` |
| Under monism, no proper part is a substance | `no_substantial_parts` |
| If modes count as parts, God is divisible (but see the corrections in `Spinoza/of-god.md`) | `god_divisible` |

## Necessity (I, P29 and P33)

| Result | Theorem |
|---|---|
| Necessary nature that determines the modes gives P33 | `p33` |
| Given a necessary nature, determination is equivalent to P33 | `determines_iff_necessitarian` |
| Causes within each world (P28) leave the whole series contingent | `series_p28`, `series_contingent` |

## Parallelism (II, P7)

| Result | Theorem |
|---|---|
| Axiom 4 gives only "causes imply dependence of ideas" | `axiom4_not_enough` |
| Identity of mind and body, plus no cross-causation, removes all causation | `barrier_collapses` |
| With causation relative to attributes, identity does not give parallelism | `identity_not_enough` |

Full account of Part I: `Spinoza/of-god.md`.
Summary for readers: `Spinoza/writeup.md`.
Prior work: `Spinoza/literature.md`.
