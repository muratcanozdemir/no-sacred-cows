# What the axioms carry: what a proof checker asks of Gödel

## The question

What do Gödel's axioms give, and at what price? We wrote the steps in Lean, a language whose proofs are
checked by machine. A proof shows that a conclusion follows from stated
premises; a countermodel shows that it does not follow from *those* premises.
Neither says whether a premise is true, or badly translated. Many theorems are
very short: the content is in the premise.

## What we found

1. From Scott's five axioms something is Godlike in every world, using symmetric access and not all of S5 (`necessarily_god`); there is at most one (`at_most_one`).
2. Whatever is true is then necessarily true (`modal_collapse`).
3. With the manuscript's definition of essence the axioms are inconsistent (`manuscript_refutes_itself`).
4. Scott's axioms are consistent (`consistent`), and any individual can be the Godlike one in a model (`any_individual_can_be_god`).
5. With no worlds at all: that Godlikeness is positive, that nothing positive is empty and that positivity passes to what is entailed already give such a being (`short_proof`), so whoever doubts the being has as much reason to doubt that the property is positive (`godlike_positive_needs_god`). These premises bring no collapse (`short_premises_not_collapse`).
6. Gödel's own remark that if every property of a thing is necessary to it, every compatible system of properties has a thing (“der schlechte Weg”) holds, and overgenerates: anything describable and possibly instanced is instanced (`rigid_everything_overgenerates`); a property that is instanced at one world and not another is not rigid (`rigid_everything_needs_no_contingent_instance`).
7. Hartshorne's proof from the possibility of a perfect being and Anselm's principle that it could not exist contingently needs only a symmetric frame (`hartshorne_kb`, `hartshorne_needs_symmetry`), and Anselm's second and third chapters say the same in it (`anselm_two_ways_equivalent`). Gödel's lifting of them to properties, that positive properties are necessarily positive and that what is possibly positive is positive, are one premise given the first axiom (`a4_iff_possibly_positive`).
8. Anderson's emendation, with only half of the first axiom and Godlike as having necessarily just the positive properties, still gives an existing Godlike being in every world (`necessarily_god_a`) and brings no collapse (`no_collapse`).

## What is not ours

All of the main results are known. Anderson's emendation was verified in Isabelle by Fuenmayor and Benzmüller. The rest are Benzmüller's, Woltzenlogel Paleo's and Sobel's, and the link to Hartshorne and Anselm is Kanckos and Lethen's. See `literature.md`. We claim nothing as new.

## Limits

Except in Anderson's variant, individuals are ranged over whether or not they exist at a world. The 1970 manuscript itself was not read, only Gödel's notes on Hartshorne as transcribed and translated by Kanckos and Lethen. Anderson's paper and Fitting's textbook were not read, and Fitting's variant is not formalised. Verdicts are one reading, not reviewed by a scholar.
