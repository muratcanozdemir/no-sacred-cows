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

## What is not ours

The validity and the need for comparability are Oppenheimer and Zalta's; the two readings of the quantifier are Lewis's; resisting the island is Plantinga's. See `literature.md`. We claim nothing as new.

## Limits

Conceiving is a bare quantifier and greatness a bare relation. The attributes derived later in the *Proslogion* are not treated. Verdicts are one reading, not reviewed by a scholar.
