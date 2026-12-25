# One self-existent being: what a proof checker asks of Clarke

## The question

Do dependent beings require one necessary, independent being? We wrote the steps in Lean, a language whose proofs are
checked by machine. A proof shows that a conclusion follows from stated
premises; a countermodel shows that it does not follow from *those* premises.
Neither says whether a premise is true, or badly translated. Many theorems are
very short: the content is in the premise.

## What we found

1. An independent being follows from the premise that the dependent beings together have a ground in one (`independent_exists`); logic does not supply it (`series_needs_ground`).
2. “Where no part is necessary, the whole cannot be” fails: something may exist in every world though no one thing does (`composition_refutes_whole`). Clarke's other argument, that there might have been nothing, blocks this by assuming it (`empty_world_blocks`).
3. Self-existence needs that what depends on nothing exists necessarily (`independent_is_necessary`), and unity that independent beings could exist apart (`only_one_necessary`).
4. A necessary reason that necessitates gives only necessary effects (`freedom_needs_unnecessitating_reason`).
5. Eternity (V) follows from independence only if every alteration of a thing's existence comes from outside (`eternal_of_unaffected`); a being may be independent and have a lifespan of its own (`eternity_needs_outside_alteration`). Omnipresence (VI) and the motion argument of VIII rest on one move, that a ground indifferent to the index holds at every index or at none (`indifferent_ground_all_or_none`, `uniform_motion_is_rest`).
6. Clarke's first argument for one necessary being, that uniform necessity cannot ground a number, needs Leibniz's principle that things alike in every quality are one (`unity_by_indiscernibles`). Clarke denies it in his Fourth Reply, so the argument is available to him only through place (`unity_needs_indiscernibles`, `one_by_place`).
7. Intelligence (VIII): a cause has the positive perfections of its effects (`original_has_perfection`). Applied to every property it contradicts the simplicity of VI, since bodies have figure and the original being has none (`adequacy_needs_restriction`); Clarke's reply, that figure and divisibility are limitations, is the premise on which it rests. "Composition adds nothing" is true of qualities of the parts and false of properties of arrangement (`structural_property_not_inherited`), so the argument needs intelligence to be unlike number.
8. Liberty (IX): the regress argument gives an independent source of action (`independent_exists`); that it is free needs the premise that to act is to be able to do otherwise (`independence_not_liberty`, `liberty_needs_agency_premise`).
9. IX and XII pull against each other. If God necessarily does what is best and the best is unique, the world is fixed (`unique_best_fixes_choice`); the arbitrariness of the planets then needs ties among the best options (`arbitrary_world_needs_ties`), and the power to choose among indifferent options is what Leibniz denies. A unique best and a free source are consistent (`free_and_necessitated`).
10. Foreknowledge (X): it leaves the outcome open if it is a fact that depends on what happens (`soft_foreknowledge_allows_liberty`), and fixes it if it is a state at the earlier time (`hard_foreknowledge_is_not_free`). Foreseeing from a disposition, Clarke's analogy of the wise man, is of the second kind (`foreknowledge_from_the_past_not_free`).
11. A weaker principle of sufficient reason, that every truth could have had an explanation, does not stay weak: if what is explained is true, and what explains a conjunction explains its first part, it gives every truth an explanation (`weak_psr_is_strong`; without the second condition it does not, `weak_psr_needs_distribution`).

## What is not ours

Rowe's and Hume's objections, the dilemma for sufficient reason, Leibniz's point about ties, the hard/soft distinction on foreknowledge, and Oppy's collapse of the weak principle into the strong. See `literature.md`. We found no source for the overgeneration of the adequacy principle or for the dependence of the first argument for unity on Leibniz's principle; that is not a claim of novelty.

## Limits

Propositions I to III and V to X and XII. Proposition IV, the sections of X on matter and thinking, XI and the discussion of providence in XII are not formalised, and the *Discourse* on natural religion is not treated. Clarke's own scan is OCR, corrected by hand. Verdicts are one reading, not reviewed by a scholar.
