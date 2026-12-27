# The island and the being: what a proof checker asks of Anselm

## The question

Does Anselm's argument work, and does Gaunilo's island follow by the same steps? We wrote the steps in Lean, a language whose proofs are
checked by machine. A proof shows that a conclusion follows from stated
premises; a countermodel shows that it does not follow from *those* premises.
Neither says whether a premise is true, or badly translated. Many theorems are
very short: the content is in the premise.

## What we found

1. Two premises give the conclusion without modal logic: something conceivable is unsurpassed, and an unsurpassed thing that did not exist could be surpassed (`exists_in_reality`). Given the first, the second is equivalent, for unsurpassed things, to their existing (`premise_is_the_conclusion`).
2. The parallel premises about islands do not give the island: what is greater than an unreal island may be real and not an island (`parody_not_from_premises`).
3. Add that whatever surpasses an island is an island and the parody succeeds, and the island is then itself a being than which nothing greater can be conceived (`parody`, `closed_kind_is_unsurpassed`).
4. The argument from beginnings in the first chapter of the reply compares nothing unreal with anything real, and needs instead that what can be and is not could be conceived to begin (`reply_one`, `reply_needs_beginnings`).

5. The reply has a second, modal argument in its first chapter: what can be conceived and does not exist, were it to exist, could fail to be. It needs that whatever is open from one world is open back, and, with a transitive frame and an unsurpassed that stays unsurpassed where it exists, the premises give the reverse conclusion from the possibility of its not existing (`modal_reply`, `modal_reply_needs_symmetry`, `reverse_reply`).
6. The criterion of the fourth chapter, that what can be conceived not to exist is just what has a beginning, an end or parts, has a second half that says whatever has none of these exists necessarily; a thing with none of them that is merely there refutes it (`sola_is_necessity`, `sola_needs_necessity`).
7. Anselm's reply to the fool in the ninth chapter, that whoever conceives the unsurpassed conceives what cannot fail to be, moves from the content of a thought to its object, and for the unsurpassed that move is the conclusion (`ix_needs_factivity`, `factivity_is_the_conclusion`).
8. The attributes: the unsurpassed has every perfection if perfections fit together, and their fitting already requires that any two can be had together (`has_every_perfection`, `fit_needs_compossible`). Anselm's answers to the apparent conflicts, mercy with impassibility and justice with sparing the wicked, read mercy as the relief others feel and justice as what befits the supremely good, a second measure beside desert; of two equally wicked, one spared and one not, he says no reason can be seen (`merciful_impassible_fit`, `fit_not_desert`).

## What is not ours

The validity and the need for comparability are Oppenheimer and Zalta's; the two readings of the quantifier are Lewis's; resisting the island is Plantinga's; the modal argument in the reply and its symmetry problem are in the literature (Malcolm, Hartshorne, Plantinga, Leftow). See `literature.md`. We claim nothing as new.

## Limits

Conceiving is a bare quantifier and greatness a bare relation. The attributes after chapter XI, and the *Monologion*, are not treated. Verdicts are one reading, not reviewed by a scholar.
