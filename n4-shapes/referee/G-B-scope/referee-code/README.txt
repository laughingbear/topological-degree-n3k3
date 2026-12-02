Referee package for the review of 2026-12-01 (Theorem G, Theorem B, scoping): the referee's code and outputs, unchanged.
The list of scripts is in REVIEW.md section 5 (one folder up). Summary:
ref.py                                   own exact toolkit (determinants, deg, w_y, slot model, half-space sets, LP test)
refG_real.py, refG_climb.py, refG_misc.py  Theorem G on real maps, the V = 9 witness (sharp_V9.json, a copy of ../../../data/), climbs, identities
refG_model.py [V ...]                    brute force of every piece of Theorem G in the slot model; the final sign logic
refG_sat.py [V ...]                      own SAT encoder (python-sat): Theorem G at pattern level with and without the window conditions
refB_model.py                            brute force of L1, L1', L2, L3 and the test of the corrected (b') condition
refB_sat.py [V ...]                      four-ordering sum maxima, piece maxima and coupling loss, V <= 13
refB_real.py [maps] [steps]              Theorem B on real maps (random maps and climbs)
ref_hs.py                                three-way check of our scoping/hs.py; it imports hs from the hard-coded folder
                                         /home/claude/bundle/scope (the review package); to rerun it here, put ../../../scoping on
                                         the path instead (e.g. PYTHONPATH=../../../scoping, without -I)
out/                                     outputs of the scripts above
rerun/G, rerun/B, rerun/scope            the referee's reruns of our logs; rerun/scope also holds the three computations that had no
                                         log in the package: uncov13_noB.txt, pat15_7.txt, gapdist.txt
rerun/scope_copy                         the copy of our scoping folder the referee ran (as submitted, paths of the review machine)
Requirements: python3, numpy, scipy (ref_hs.py), python-sat (refG_sat.py, refB_sat.py).
