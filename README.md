# No sacred cows

Philosophical arguments taken apart in Lean 4.

Site: https://muratcanozdemir.github.io/no-sacred-cows/ · [more projects by Murat Can Ozdemir](https://muratcanozdemir.github.io/)

**Status:** builds with Lean 4.37.1.

Build: `lake build`

## Site

Seven books, six proofs of God, five doctrines in comparative theology and two
open questions (consciousness and moral status; responsibility) so far.
The books: Spinoza's *Ethics*, Hume's *Enquiry concerning Human Understanding*,
Kant's *Groundwork of the Metaphysics of Morals*, Descartes's *Meditations*,
Leibniz's *Monadology*, Berkeley's *Principles* and the chapter on identity in
Locke's *Essay*. The proofs: Anselm, Avicenna, Aquinas, Clarke, Paley and Gödel.
The doctrines: justification, Catholic, Lutheran, Reformed, Orthodox and Wesleyan; the Trinity; the Eucharist; baptism; and predestination and free will.

`premises.json` gathers every "needs a premise" into premises with sources, and
`repairs.json` retries every "fails as written"; the build fails if one is
missing. Each philosopher's files are in `site/<name>/` (Spinoza's in `site/`),
and the doctrines' in `site/theology/<doctrine>/`.

The site is generated, not written by hand: `python3 site/build.py` reads the
Lean files, the JSON files under `site/` and the texts, and writes `_site/`.
Each philosopher has a subpath (`spinoza/`, `hume/`, and so on), the doctrines
share `theology/`, and the front page lists them. Each proposition has a page,
and a map shows what cites what. The verdicts are one reading, not reviewed by a
scholar of any of these philosophers.

GitHub Actions publishes it only if `lake build` passes, `Audit.lean` finds no
`sorry`, custom axiom, opaque or unsafe declaration or assumed conclusion (and each `*/assumed.md` is
current), `Models.lean` finds a model of the hypotheses of every theorem the site shows (except
where the theorem's point is that they cannot all be true), every `Explorer.lean` under `site/` agrees with its page's JavaScript,
every `*/literature.md` names its text and translation and says how much was read, `RECURRING.md` is current, the counts in this file match the verdicts
(`site/readme.py`), the site builds, and `site/check_site.py` finds the shared theme bar on every page, no broken link and no account of
our own process.

These checks are narrower than the claims they guard. A model shows only that premises do not
contradict each other, and it may be trivial; the audit catches only a conclusion assumed
outright; the literature check matches phrases and cannot tell whether a survey is good.

`RECURRING.md` lists the premises that recur across philosophers (cause or reason for everything, chains end, a cause contains its effect, conceivability, transparency of the mind, copying, order shows an author), generated from `site/recurring.json`; the identifications are ours.

## Comparative theology

Justification, five traditions: the Council of Trent, the Lutheran
confessions, the 1999 Joint Declaration, Westminster, Dositheus and Wesley. The results are in
`Justification/writeup.md`, the texts in `Justification/literature.md`, and the
pages under `theology/`.

## Consciousness and moral status

Which verdicts about a being (an adult, an animal, a brain-damaged patient, a
machine) follow from which theory of consciousness joined to which moral
principle, what each account of valence adds, what views tying feeling to
homeostasis demand, what the standards of death say, and which of them agree
with moral status. Results:
`Consciousness/writeup.md`; texts and what was read:
`Consciousness/literature.md`; page: `consciousness/`. The beings' facts are
stipulations.

## Responsibility

Who can be blamed, as opposed to owed something: Braham and van Hees's theorem
that responsibility among many has voids or fragmentation short of a dictator,
six tests of when someone is not to blame (Aristotle, M'Naghten, Kansas, German
law, the Rome Statute and the Model Penal Code), the regress from ignorance and
Strawson's basic argument, and whether a blamable being is always owed
something. Results: `Responsibility/writeup.md`; texts and what was read:
`Responsibility/literature.md`; page: `responsibility/`. The facts about acts
and beings are stipulations.

## The Trinity

Why the Latin church says the Spirit is from the Son (Aquinas, *Summa* I q.36
a.2) and the Greek church does not (Photios, the *Tomus* of 1285), and what
"is" must mean if each person is the one God (the *Quicumque*, Lateran IV).
Results: `Trinity/writeup.md`; texts and what was read: `Trinity/literature.md`
page: `theology/trinity/`. Not read: Maximus, Palamas,
Basil, the *Formula of Concord*, and the Greek of Photios and the *Tomus*.

## The Eucharist

What "this is my body" says, where the body is if it is at the altar and in heaven,
and whether the bread remains: Lateran IV, Trent, Aquinas III q.75–78, the
Lutheran confessions, Calvin and the Reformed confessions, Zwingli, the Baptist
Confession, Dositheus and Damascus. Results: `Eucharist/writeup.md`; texts and
what was read: `Eucharist/literature.md`; page:
`theology/eucharist/`. Not read: the Latin and German, Solid Declaration VIII,
the *epiclesis*, and Aquinas III q.80.

## Baptism

What baptism gives, what the baptized person's faith has to do with it, whether it
is necessary, and when it is valid: Trent session 7, the Augsburg Confession and
Small Catechism, Heidelberg and Westminster, Dositheus, Tertullian and Cyril.
Results: `Baptism/writeup.md`; texts and what was read: `Baptism/literature.md`
page: `theology/baptism/`. Not read: Calvin, Augustine, Cyprian's letters on heretical baptism.

## Predestination and free will

Whether foreknowledge, the decree and the creature's freedom can hold together:
Boethius, Augustine, Aquinas, Trent session 6, the Westminster Confession, the Canons of
Dort, the Formula of Concord and Dositheus. Results: `Predestination/writeup.md`;
texts and what was read: `Predestination/literature.md`; page:
`theology/predestination/`. Not read: any Arminian document, Molina, Luther's *Bondage of
the Will*, Calvin, Augustine on grace.

## Why the traditions divide

Across the five doctrines and the rule of faith, 23 atoms divide the traditions'
documents. Among the seven positions read, if each disagreement turns on exactly one
premise, the dissents fall into seven patterns: at least seven premises are needed, and
seven are enough (`Fragmentation/Roots.lean`). The number belongs to that choice of
positions. Leaving out any one of them gives five or six, and leaving out the Orthodox,
the memorialist and the Baptist gives four. It also rests on the one-premise condition:
if a disagreement may turn on several premises at once, three are enough and two are not. The Reformed hold what the Lutheran and
the Wesleyan hold, and those two are not comparable. The Baptists are parted from the
Reformed by infant baptism alone. A decision tree over the seven
premises sorts the positions read (`Fragmentation/Tree.lean`). Results:
`Fragmentation/writeup.md`; what was read: `Fragmentation/literature.md`; the page
is `theology/fragmentation/`.

## Hume, *An Enquiry concerning Human Understanding*

All twelve sections, divided by us into 75 arguments that account for all 132
paragraphs. Each has a theorem or countermodel. As with Spinoza, that is not the
same as each being proved: many theorems take the argument's steps as
hypotheses. The text is Project Gutenberg 9662.

| Follows | Needs a premise | Restates | Fails as written | Not proved |
|---|---|---|---|---|
| 15 | 35 | 4 | 14 | 7 |

| Result | Theorem |
|---|---|
| Any past can be continued either way (§4) | `H4.a7` |
| Uniformity in every respect is inconsistent | `H4.a8_needs_restriction` |
| A regress in place of the circle warrants nothing if chains end | `H4.a8_regress` |
| Most samples match their population, but that needs a prior to reach the sample in hand | `H4.a8_most_samples_match`, `H4.a8_needs_prior` |
| With every run equally likely, the past teaches nothing | `H4.a8_sequences` |
| With every proportion equally likely, `n` successes make the next `n+1` to 1 | `H4.a8_needs_no_apriori` |
| The missing shade refutes the Copy Principle as universal (§2) | `H2.a5_refutes_copy` |
| The two definitions of cause come apart (§7) | `H7.a8_refutes_equivalence` |
| The maxim on miracles is right for yes-or-no reports and wrong for a lottery (§10) | `H10.a5_type`, `H10.a5_refutes_maxim` |

None of these is claimed as new. Summary: `Hume/writeup.md`. Accounts by
section: `Hume/of-ideas.md`, `of-induction.md`, `of-necessity.md`,
`of-miracles.md`, `of-scepticism.md`. Prior work: `Hume/literature.md`. Theorems
that assume their point: `Hume/assumed.md`.

## Kant, *Groundwork of the Metaphysics of Morals*

The whole book, divided by us into 74 arguments. With the paragraphs listed as
carrying none, they account for all 163. Each has a theorem or countermodel,
which is not the same as each being proved. The text is Abbott's translation,
Project Gutenberg 5682.

| Follows | Needs a premise | Restates | Fails as written | Not proved |
|---|---|---|---|---|
| 31 | 22 | 8 | 12 | 1 |

| Result | Theorem |
|---|---|
| "Conformity to law in general" does not single out one test (§I) | `K1.a13_refutes_unique` |
| The universal false promise pays if those in need are few and unmarked (§II) | `Practice.universal_needs_common_need` |
| Every one-place maxim for a crowded good is self-defeating when universal (§II) | `Courts.every_choice_fails` |
| The suicide argument needs a teleological premise (§II) | `K2.a12_needs_office` |
| A maxim drawn to fit only the agent passes (§II) | `K2.a13_needs_wide_maxim` |
| Universal form and self-concern leave egoism or concern for all, and do not choose (§II) | `Reasons.egoism_or_all` |
| Laws that can be kept in any smaller number need not form a kingdom together (§II) | `Union.parts_refutes_whole` |
| Killing from hatred passes two readings of universal law and breaks humanity (§II) | `K2.a37_refutes_equivalence` |

The main difficulties are known; `Kant/literature.md` says whose. Summary:
`Kant/writeup.md`. Accounts: `of-the-good-will.md`, `of-the-imperative.md`,
`of-freedom.md` in `Kant/`. Theorems that assume their point: `Kant/assumed.md`.

## Descartes, *Meditations on the First Philosophy*

All six Meditations and Gassendi on the fifth, divided by us into 76 arguments. With the paragraphs listed
as carrying none, they account for all 126. Each has a theorem or countermodel,
which is not the same as each being proved. The text is Veitch's translation, as
published by Standard Ebooks. Descartes's Replies to the first six sets of
Objections (tr. Haldane and Ross) bear on the premises and repairs.

| Follows | Needs a premise | Restates | Fails as written | Not proved |
|---|---|---|---|---|
| 19 | 37 | 9 | 11 | 0 |

| Result | Theorem |
|---|---|
| "I was persuaded, so I existed" needs that what thinks exists (II) | `D2.a2_needs_presupposition` |
| The thoughts do not say whether one subject has them all (II) | `D2.a7_not_recoverable` |
| Clarity gives the rule of truth only if it is the first certainty's whole ground (III) | `D3.a1_needs_only_ground` |
| An unknown faculty defeats the proof that I do not preserve myself (III) | `D3.a18_refutes_transparency` |
| Every existence-including nature being had, anything is (V) | `D5.a4_needs_restriction` |
| The circle yields nothing without a member certain on its own (V) | `Circle.needs_a_start`, `Circle.any_one` |
| One nerve signal for two causes cannot be read rightly for both (VI) | `D6.a15`, `D6.a15_best` |

The main difficulties are known; `Descartes/literature.md` says whose. Summary:
`Descartes/writeup.md`. Accounts: `of-doubt.md`, `of-god.md`, `of-body.md` in
`Descartes/`. Theorems that assume their point: `Descartes/assumed.md`.

## Leibniz, *Monadology*

All ninety sections, with 55 arguments as divided by us; the other sections are
listed as carrying none. The count takes in the essay *On the Ultimate Origination
of Things*. Each argument has a theorem or countermodel, which is not the same as
each being proved. The text is Latta's translation.

| Follows | Needs a premise | Restates | Fails as written | Not proved |
|---|---|---|---|---|
| 13 | 29 | 8 | 5 | 0 |

| Result | Theorem |
|---|---|
| Simples need borrowed reality to end, not division (§2) | `units_without_last_part` |
| No two are alike just when there is no symmetry (§9) | `identity_of_indiscernibles_iff` |
| A closed monad that feels everything mirrors the whole (§56) | `Monad.mirrors` |
| A necessary sufficient reason leaves nothing contingent (§38) | `necessary_reason_refutes_contingency` |
| God is possible just when no positive natures exclude one another (§45) | `god_possible_iff_nothing_excludes` |
| Conserving force and direction does not fix the outcome (§80) | `conservation_not_determination` |

`Leibniz/literature.md` says what was known and what was read. Summary:
`Leibniz/writeup.md`. Accounts: `of-substances.md`, `of-god.md`, `of-the-world.md`
in `Leibniz/`. Theorems that assume their point: `Leibniz/assumed.md`.

## Berkeley, *A Treatise Concerning the Principles of Human Knowledge*

The Introduction and all 156 sections of Part I, with 64 arguments as divided by
us; the other sections are listed as carrying none. Each argument has a theorem or
countermodel, which is not the same as each being proved. The count takes in a
passage of the *Three Dialogues*. The text is Project Gutenberg 4723.

| Follows | Needs a premise | Restates | Fails as written | Not proved |
|---|---|---|---|---|
| 17 | 33 | 5 | 5 | 4 |

| Result | Theorem |
|---|---|
| Three premises about conceiving leave nothing unconceived (§23, after Kearns) | `master` |
| Contents as bare propositions make conceiving anything conceive everything | `about_needs_structured_contents` |
| The inseparability argument states the converse of what it needs (§10) | `converse_refutes_mind_only` |
| Turned round, it holds just when colour cannot be disregarded (§10) | `inseparable_iff_attention` |
| The particular diagram captures all only with an abstract figure (Intro.16) | `all_figures_iff_proved`, `settled_figures_need_cases` |
| Likeness as shared quality is the conclusion it is brought to support (§8) | `likeness_iff_no_shared_quality` |
| Hidden parts give a rule for any course of ideas (§60 to §66) | `hidden_parts_give_any_course` |
| A cause for each idea is not one cause for all (§29, §30) | `each_caused_not_one_cause` |

`Berkeley/literature.md` says what was known and what was read. Summary:
`Berkeley/writeup.md`. Accounts: `of-abstraction.md`, `of-principles.md`, `of-objections.md`,
`of-nature.md`, `of-spirits.md` in `Berkeley/`. Theorems that assume their point:
`Berkeley/assumed.md`.

## Locke, *Essay*, II.xxvii, "Of Identity and Diversity"

All 31 sections of the chapter, with 31 arguments as divided by us; §29 carries
none. Each argument has a theorem or countermodel, which is not the same as each
being proved. The text is Project Gutenberg 10615.

| Follows | Needs a premise | Restates | Fails as written | Not proved |
|---|---|---|---|---|
| 9 | 12 | 6 | 4 | 0 |

| Result | Theorem |
|---|---|
| Four claims about persons and desert clash, and no three of them do | `four_claims_iff`, `any_three_consistent` |
| Sufficiency alone settles sameness and never difference | `sufficiency_settles_only_sameness` |
| Without transitivity there are no persons to count | `persons_countable_iff` |
| Chains give the person deeds that cannot be recollected (§26) | `chain_repair_not_pairwise` |
| One shared recollection makes two into one | `shared_recollection_unites` |

The main difficulties are known; `Locke/literature.md` says whose. Summary:
`Locke/writeup.md`. Accounts: `of-things.md`, `of-persons.md` in `Locke/`.
Theorems that assume their point: `Locke/assumed.md`.

## Proofs of God

Six arguments, each with its own pages and explorer. Each step has a theorem or
countermodel, which is not the same as each being proved. Most of the main points
are known; each `literature.md` says whose, and what was read.

| Proof | Text | Follows | Needs a premise | Restates | Fails | Chief finding |
|---|---|---|---|---|---|---|
| Anselm, `Anselm/` | *Proslogion* II to XI, Gaunilo, the reply | 4 | 11 | 0 | 2 | The island follows only if what surpasses an island is an island (`parody_not_from_premises`) |
| Avicenna, `Avicenna/` | excerpts on the Necessary Existent | 2 | 9 | 1 | 0 | The premise is one cause of the whole (`needs_one_cause`) |
| Aquinas, `Aquinas/` | *Summa* I.2.3 and I.46, *Contra Gentiles* I.13, *De ente* c.4 | 1 | 14 | 0 | 3 | The third way shifts its quantifiers (`shift_refutes_third_way`) |
| Clarke, `Clarke/` | *Demonstration* I to III, V to X, XII | 2 | 14 | 2 | 3 | The first argument for unity needs the principle Clarke denies to Leibniz (`unity_needs_indiscernibles`) |
| Paley, `Paley/` | *Natural Theology* I to III, VI, XXII to XXVI | 1 | 11 | 1 | 0 | A contriver of nature must show no contrivance (`designer_regress`) |
| Gödel, `Godel/` | the 1970 proof, Scott's version | 4 | 2 | 2 | 1 | The axioms collapse necessity (`modal_collapse`) |

Not treated: the kalām argument, moral arguments, and the variants of Gödel's
proof by Anderson and Fitting. Arguments for God inside Spinoza, Descartes,
Leibniz and Berkeley are with those books.

## Spinoza: coverage

Every proposition of the *Ethics*, Parts I to V, has a theorem or a recorded
covering theorem. That is not the same as every proposition being proved from
Spinoza's definitions and axioms. Often the theorem takes the demonstration's
steps as hypotheses and checks only that they suffice, and in some the
hypothesis says nearly what the conclusion says. The accounts list which premises
had to be added and where a step fails. Prefaces, definitions and appendices are
not formalised. `Spinoza/assumed.md` lists theorems that assume their point.


| Part | Lean | Account |
|---|---|---|
| I, Of God | `Spinoza/*.lean` | `Spinoza/of-god.md` |
| II, Of mind | `Mind`, `Knowledge`, `Reason`, `Gaps` | `Spinoza/of-mind.md` |
| III, Of the emotions | `Affects`, `Emotions`, `Gaps` | `Spinoza/of-affects.md` |
| IV, Of human bondage | `Bondage` | `Spinoza/of-bondage.md` |
| V, Of human freedom | `Freedom` | `Spinoza/of-freedom.md` |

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
existence as a premise. Many of P8 to P36 are formalised only in part.

## What follows from God (P16, P21, P28)

| Result | Theorem |
|---|---|
| If everything follows from God without infinite regress, P21 leaves nothing finite | `no_finite_things` |
| P21 and P28's regress hold together | `regress_p21`, `regress_p28` |
| In that world no finite thing follows from God | `regress_not_follows` |
| With unending derivations, they all do | `regress_follows_unending` |

So it turns on whether "follows" requires a derivation that bottoms out.

## Why anything follows (I, P16)

| Result | Theorem |
|---|---|
| D6 alone allows that nothing follows | `definition_alone` |
| Something under each attribute, and no shared modes, give infinitely many | `p16_infinitely` |
| Without the second, one mode can serve every attribute | `shared_mode_not_infinite` |
| "Infinitely many" does not give "all that can be conceived" | `infinitely_not_all` |

## Reality, essence, power, intellect

| Result | Theorem |
|---|---|
| D4 does not tie reality to number of attributes (P9) | `p9_needs_measure` |
| Treating each attribute as its substance gives P10, and one attribute each | `p10_by_identity`, `identified_attributes_collapse` |
| Essence as what holds in every world equals any necessary existence (P20, P34) | `essence_is_any_necessary_existence` |
| Infinite modes come from attributes if their chains end (P23) | `p23`, `p23_needs_wellfounded` |
| P24 needs more than D1 | `p24`, `d1_allows_caused_self_cause` |
| A necessary cause determines in every world (P27) | `p27` |
| P30's "nothing else" follows, its "must comprehend" does not from A6 | `p30_nothing_else`, `p30_not_all` |
| P35, with power read as possibility, is P33 | `p35_iff_necessitarian` |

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

## Mind (II)

| Result | Theorem |
|---|---|
| No causation across attributes, if a mode involves only its own (P6) | `p6`, `p6_needs_only_own` |
| Ideas of one attribute's modes are not all the ideas there are | `thought_exceeds` |
| Substance is not of the essence of man (P10) | `p10` |
| On a modal reading, II, A1 clashes with I, P33 | `a1_clash` |
| P13 needs each affection to occur in one thing only | `p13`, `p13_needs_one_subject` |
| A finite mind has no adequate idea of a particular thing | `no_adequate` |
| A finite mind cannot have an endless series of distinct ideas of ideas | `reflection_repeats` |
| A common notion caused by ideas of particulars would not be adequate (P38) | `p38_not_from_particulars` |
| What follows from adequate ideas is adequate (P40) | `p40` |

## The emotions (III)

| Result | Theorem |
|---|---|
| "Passive only through inadequate ideas" needs one idea to each effect (P3) | `e3p3_passive`, `e3p3_needs_one_source` |
| A definition can hold of a thing that then ends by itself (P4) | `candle_affirms_and_ends` |
| Not harming oneself does not give resisting threats (P6) | `p6_not_from_p4` |
| Persisting does not give seeking more power (P12) | `p12_needs_more` |

## Bondage and freedom (IV, V)

None of these is claimed as new, and Spinoza answers some in his notes. See the
last survey in `Spinoza/literature.md`.

| Result | Theorem |
|---|---|
| Something stronger than everything does not mean man is infinitely surpassed (IV, P3), unless external powers add | `E4.p3_needs_unbounded`, `E4.p3_joint` |
| The reductio for IV, P4 applies I, P21 to what does not follow from an attribute absolutely | `E4.p4`, `E4.p4_needs_bridge` |
| "Good for human nature" is not "good for each" when a good cannot be shared (IV, P35) | `E4.p35_needs_common_good` |
| "Break faith only to escape death" can be universal without ending common laws (IV, P72) | `E4.p72_narrow_rule` |
| A clear conception of something in a state is not one of the state (V, P4) | `E5.p4_not_of_the_whole` |
| God's intellectual love clashes with V, P17 if it is love as III defines it (V, P35) | `E5.p35_against_p17` |
| The idea of the body's essence is not among the ideas II, P13 says constitute the mind; V, P23 needs the idea of the body in act to involve it | `E5.essence_never_constitutes`, `E5.p23_needs_involvement` |
| Eternity of a cause does not pass to its effect unless the cause is a complete one (V, P33) | `E5.p33_needs_adequacy` |

Each account ends with a table of the premises added, the repairs tried and
their sources, generated from `site/premises.json` and `site/repairs.json`.

Full account of Part I: `Spinoza/of-god.md`.
Account of Part II: `Spinoza/of-mind.md`. Much of it is not formalised.
Account of Part III: `Spinoza/of-affects.md`.
Parts IV and V: `Spinoza/of-bondage.md`, `Spinoza/of-freedom.md`.
Summary for readers: `Spinoza/writeup.md`.
Prior work: `Spinoza/literature.md`.
