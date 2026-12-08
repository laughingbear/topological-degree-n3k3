# Cold reviews behind this addendum

Each review was run by Laughing Bear in a fresh AI session (Claude Fable 5.1) that received the claims and our code,
re-implemented the computations with its own code, and read the proofs adversarially. The reports are reproduced as
received (internal file names in them refer to our working folders).

| report | what it reviewed | verdict |
|---|---|---|
| `fold-REPORT.md` (6 Dec 2026) | the fold lemma (Lemma 20.1), the fold-system computations on the 3,540 neighbourly 10-vertex spheres and on C(V,4) | fold lemma CONFIRMED (proof checked line by line; holds with no relation between the signs; no reference found); census CONFIRMED with a gap the reviewer closed |
| `king-bound-REPORT.md` (6 Dec 2026) | the edge lemma (Lemma 20.2), the king's graph and its independence number, Theorem 20.3 | all CONFIRMED; the reviewer replaced our SAT-based argument for the edge lemma by the rank-2 turning proof used in §3; one wording error corrected in the reviewed draft ("strictly below the cap" is false at V = 7, 9) |
| `samesign-REPORT.md` (6 Dec 2026) | Proposition 20.5 (same-sign insertion) and the theorem it completes | CORRECT after two text fixes, both used here: the wrap-around position via the rotation automorphism, and the elementary degree argument of step 4; the reviewer's checks are `../code/referee_checks_samesign.py` |

| `addendum20-REPORT.md`, `referee-addendum20-2026-12-07.zip` (7 Dec 2026) | this write-up: every proof line by line, faithfulness, novelty statements, reproduction of the four scripts | theorem stands; one hypothesis WRONG as stated (Lemma 20.2 said "not cyclically adjacent", must be "cyclic distance ≥ 3"; the king bound is unaffected) and 12 wording fixes, all applied; supplied the closed formula det = 16 Π sin for the minors of the Theorem C map and the observation that the wrap-around insertion needs no rotation argument; its zip holds its own checks (40-digit insertion runs, king-graph facts to V = 30, edge lemma on real maps) |

Sections of the reports that concern other material (the mixed-sign probes, sections 4–8 of our same-sign record (in the
reviewed draft), the pure-fold computations) are outside this addendum.
