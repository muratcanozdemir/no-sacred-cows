# Theorems that assume their point

Produced by `lake env lean Audit.lean`: a mechanical check over the 433 theorems in this project. It reports two
things. It does not judge whether a premise is reasonable, and it misses
conclusions assumed in a less literal way, so the lists are a floor.

## The conclusion is literally a hypothesis (3)

These check nothing.

`E2.p16`, `E4.p58`, `E5.p6`

## The proof applies one hypothesis, once (39)

The hypothesis does all the work. Some are fair: the demonstration is itself a
single citation.

`E1.p11`, `E2.p17`, `E2.p18`, `E2.p19`, `E2.p20`, `E2.p23`, `E2.p37`, `E2.p45`, `E2.p46`, `E2.p49`, `E3.p10`, `E3.p13`, `E3.p18`, `E3.p20`, `E3.p21`, `E3.p27`, `E3.p34`, `E3.p36c`, `E3.p42`, `E3.p46`, `E3.p53`, `E4.p6`, `E4.p15`, `E4.p21`, `E4.p26`, `E4.p36`, `E4.p45c`, `E4.p48`, `E4.p59`, `E4.p60`, `E4.p62`, `E5.p1`, `E5.p3c`, `E5.p8`, `E5.p12`, `E5.p33`, `E5.p36`, `E5.p40c`, `series_p28`
