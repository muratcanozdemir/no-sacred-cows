# Challenges to the readings of A4, A5 and P16

## A4: "knowledge of an effect depends on and involves knowledge of a cause"

**Reading used:** if x causes y, y is conceived through x.

**Challenge:** the reading is too weak. The proof of P25 argues from "God is not
the cause" to "can be conceived without God", which is the converse. With both
directions, causing and being conceived through are one relation reversed.

- P25 and the missing half of II, P7 follow.
- P7 follows from D3 alone (`p7_from_converse`).
- `p25_needs_converse` then only shows what the one-way reading misses.
- P36 still does not follow (`both_directions_p36_fails`).

**Cost:** A4 as worded states one direction. The other has to be defended as
something Spinoza takes for granted.

**Counter-challenge (Morrison 2013):** the wording does not give the converse,
and P25 can be rebuilt without it (`p25_morrison`), at the price of a premise
that does the work (`d3_iff_god_causes_all`). See `Spinoza/literature.md`.

**Verdict:** disputed. My earlier preference for the two-way reading was formed
without knowing this argument.

## A5: "things which have nothing in common"

**Reading used:** nothing in common means no shared attribute.

**Challenges:**
- If any shared property counts, nothing ever lacks something in common, and P3
  never applies (`anything_in_common`). Some restriction is needed.
- D4 ties attributes to substance. Giving modes attributes, as `cosmos` does,
  uses one relation for "constitutes the essence of" and "is a mode under".
  These should be two relations.
- The note to P17 says that if intellect belonged to God's essence, it would
  have nothing in common with ours but the name, and also that it would be the
  cause of ours. Set beside P3, that is a contradiction. The passage is
  conditional, and Spinoza rejects the condition, so it may be read as a
  reductio. The same passage says a cause differs from its effect in what the
  effect gets from it, which is hard to square with P3 either way.

**Spinoza's answer (Letter 64):** differing in essence and existence does not
amount to having nothing in common, since effects generally differ so from their
causes. This removes most of the force of the P17 objection.

**Verdict:** shared attribute is the reading that makes P2, P3 and P6 work, and
it is compatible with that answer.

## P16: "from the necessity of the divine nature must follow infinite things"

| Reading | Result |
|---|---|
| Logical consequence of the definition and axioms | No mode follows: `cosmos Empty` satisfies the premises and contains only God (`modes_still_not_fixed`) |
| Finite derivation from God | With P21, nothing finite follows (`no_finite_things`) |
| Unending chains allowed | Finite things follow in the regress model (`regress_follows_unending`) |
| Nature determines the modes | Equivalent to P33, given a necessary nature (`determines_iff_necessitarian`) |
| Everything conceivable exists | Gives P33 (`full_necessitarian`), but fails if two conceivable modes exclude each other (`full_excludes_rivals`) |

**Challenge:** the demonstration compares this with properties following from a
definition, which suggests the first reading. On that reading the premises
formalised here do not deliver P16.

**Already raised:** Tschirnhaus put this to Spinoza (Letters 82-83). Garrett
argues "follows from" is not classical entailment, which would undercut the first
row of the table.

**Verdict:** P16 is an extra premise in this project, not a theorem. The open
question is what in D6 could make it one; "infinite attributes, each expressing
infinite essence" is the phrase to formalise.
