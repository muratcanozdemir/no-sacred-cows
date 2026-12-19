# Theorems that assume their point

Written by `lake env lean Audit.lean`: a mechanical check over the 55 theorems
in this project. It does not judge whether a premise is reasonable. It only finds
conclusions assumed literally, so both lists are a floor: a conclusion can be
assumed in two or three hypotheses that merely chain into it, and many here are.

## The conclusion is literally a hypothesis (0)

These check nothing.

None.

## The proof applies one hypothesis, once (1)

The hypothesis does all the work. Some are fair: the demonstration is itself a
single citation.

`History.not_two_things_one_beginning`
