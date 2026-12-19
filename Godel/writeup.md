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

## What is not ours

All of the main results are Benzmüller's, Woltzenlogel Paleo's and Sobel's. See `literature.md`. We claim nothing as new.

## Limits

Individuals are ranged over whether or not they exist at a world. The manuscript was not read. Variants that avoid collapse by changing the definitions are not formalised. Verdicts are one reading, not reviewed by a scholar.
