# Theorems that assume their point

Written by `lake env lean Audit.lean`: a mechanical check over the 170 theorems
in this project. It does not judge whether a premise is reasonable. It only finds
conclusions assumed literally, so both lists are a floor: a conclusion can be
assumed in two or three hypotheses that merely chain into it, and many here are.

## The conclusion is literally a hypothesis (0)

These check nothing.

None.

## The proof applies one hypothesis, once (6)

The hypothesis does all the work. Some are fair: the demonstration is itself a
single citation.

`D1.a5`, `D2.a4`, `D5.a2`, `D5.a3_by_power`, `D5.a5`, `D6.a17_needs_no_coherent_dream`
