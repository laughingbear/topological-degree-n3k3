# Cold reviews behind this addendum

Each review was run by Laughing Bear in a fresh AI session (Claude Fable 5.1) that received the claims and our code,
re-ran the computations (all but the reduction review with an encoder of its own) and read the proofs adversarially. Reports are reproduced as received
(internal file names in them refer to our working folders).

| file | what it reviewed | verdict |
|---|---|---|
| `strip-rung1-REPORT.md`, `referee-SVstrip-2026-12-07.zip` (7 Dec 2026) | F1 in sign form, the strip lemma, the hook description, rung 1, the prefix-law data at V = 10, 12, 14 | all CONFIRMED (sign-only consequences of F1); fixes used here: corrected hook bound (not used in this write-up), first-diagonal exclusion credited to the earlier king-bound review, prefix law stated as a conjecture |
| `rung2-REPORT.md`, `referee-rung2-2026-12-07.zip` (7 Dec 2026) | Theorem 21.4: the chain, its exactness, the certificate, the induction, ε = +1 on the staircase | CONFIRMED, no fatal or must-fix findings; the reviewer supplied the Vandermonde argument for ε = +1 and the sharpness values under all GP relations; the zip holds its own encoder, chain and certificate |
| `reduction-P230-REPORT.md` (6 Dec 2026) | item B: the single-vertex computations (m(V), rows, trade-off frontier) and the induction remark that (S_V) for all V gives |deg| ≤ D(V) | CORRECT as computation; induction remark CORRECT (deletion identity: ε agrees on rows ≥ 3, checked V = 7..15) |

| `addendum21-REPORT.md`, `referee-addendum21-2026-12-07.zip` (7 Dec 2026) | this write-up: every proof line by line, faithfulness, novelty, reproduction of all six scripts | every proof correct, every number reproduced; three statements wrong as written (rung-1 formula b_1 + (m − 1), "thirteen" values, the list of n logically needed at odd V) and about a dozen wording/citation fixes, all applied; supplied the reflection argument for the preceding vertices and the real-map sharpness of V − 5 at V = 9, 10; its zip holds its own encoder and checks |

A second, structured proof of rung 2 (six rule families, three lock invariants, an automaton potential) was also reviewed and
confirmed (7 Dec 2026); it gives the same theorem and is not included here.
