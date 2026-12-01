Referee package for review-halfspace-2026-11-30.  REPORT.md is the report.  All code is the referee's own; nothing is
copied from the authors' code/ directory (run_hq.py only launches their hq.py unchanged; verify_third.py calls their fr.deg
as a cross-check).  Scripts take the path of the authors' code/ directory as first argument where needed.

td.py                exact integer implementation of section 0 (facets, signs, degree, n_k, link degrees, S(U), twist, delete)
test_basic.py        u-independence, Lemma W, Lemma A, A1, A2 (incl. U containing facets), D1, D2      -> out/test_basic.txt
general_sphere.py    A1/A2 on cross-polytope boundaries, dimensions 2..6                               -> out/general_sphere.txt
c1.py                two-views identity C1 (and C2, C3), convention discrimination                     -> out/c1.txt
c4.py                search for the largest winding number over all planes (C4)                        -> out/c4.txt
claimE.py            Claim E on inscribed polygons                                                     -> out/claimE.txt
f123.py              F1, F2, F3 reproduced exactly                                                     -> out/f123.txt
f4.py                statement (U): independent witnesses, exact re-evaluation                         -> out/f4.txt
f5_mine.py           own SAT encoding of F5; 'validate' mode checks it on real maps                    -> out/f5_mine_*.txt, f5_validate.txt
run_hq.py            runs the authors' hq.py                                                           -> out/f5_authors_V9-11.txt
attack.py            hill-climbing attack on Pair Lemma, Triple Lemma, (H)                             -> out/attack_*.txt
attack_h.py          targeted half-space attack on (H) at small h                                      -> out/attack_h_halfspace.txt
verify_counter.py    exact verification of counterexample candidates                                   -> out/counterexamples_verified.txt
verify_third.py      third implementation + authors' fr.deg on the counterexamples                     -> out/counterexamples_third_check.txt
pairsat.py           SAT attack/proof of Pair and Triple Lemma in the chirotope relaxation             -> out/pairsat_*.txt
pairsat_validate.py  checks the pairsat encoding against exact S(U) on real maps                       -> out/pairsat_validate.txt
