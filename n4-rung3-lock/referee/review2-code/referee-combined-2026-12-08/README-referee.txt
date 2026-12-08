referee-combined-2026-12-08.zip — referee's code and logs for the combined cold review of 2026-12-08
(Part A: Addendum 22 write-up; Part B: P291-P296). Report: REPORT-combined-coldreview-2026-12-08.md.
Corrected draft: topdeg-addendum22-draft-2026-12-08-CORRECTED.md.
Requirements: Python 3, python-sat, numpy. No package code is imported except where stated. Run from this folder.

Own encoder
  ref_enc.py            chirotope variables with permutation signs, 3-term GP clauses, one-directional sink literals, totalizer;
                        relation systems (all GP; F_R in three variants; the two P293 6-sets); max_total, word_sat
  b0_selftest.py        self-tests (real determinant signs, 3840 six-point chirotopes, eps = +1, sink exactness)        -> b0.log
Part A
  a_checks.py           F6 controls at the sharp ranges, window maxima in F6 / F_R / all GP, Lemma 22.2 on explicit models,
                        lock words against L_3                                                                           -> a_checks.log
  a_rung3_direct.py V   rows 1-6 of the whole staircase under all GP: max = 4b-6 at V = 10, 12, 14, 16 (18)              -> a_rung3_direct.log
  a6_pickle_scan.py DIR scan of the packaged pickles before loading
  a6_verify_rerun.log, a6_VERIFY_rerun.json   rerun of the package's `p287g_closure.py verify` (byte-identical JSON)
Part B
  b1_middle_law.py      B1: k-column maxima, all GP (V = J+k+1 or J+k+2) and F_R                                         -> b1.log, b1_extra.log
  b2_j2j.py             B2: five-system table; F_R + the two 6-sets, each alone, neither                                 -> b2.log
  b2_xpairs.py          B2 fine print: which sets {0,x,R,R+1}+{c,c+1} (singles, pairs) forbid j 2 j                      -> b2.log
  b3_registers.py       B3: mechanical cross-checks of the proof in the report                                          -> b3.log
  b4_chain.py           B4: the rung-2 chain rebuilt by brute force (no SAT, no package code)                            -> b4_chain.npz
  b4_registers.py       B4: registers, joint table, profile classes, seven-sign potential checked edge by edge, six-sign
                        core refutation chain, interval test, indispensable signs                                       -> b4.log
  b4_labels.py          B4: least and greatest seven-sign potential, label table                                        -> b4_labels.log
  b4_compare_chain.py   B4: entry-by-entry comparison with the package's p247_chain.pkl                                  -> b4_compare.log
  pkg_p295_registers_run.log   output of the package's p295_registers.py as shipped
  b5_rung3_law.py       B5: the law in F_R + two 6-sets per column (also one set, views only, rungs 4 and 5)             -> b5.log
  b5_cegar_check.py     B5: runs the package's p296_lib.cegar and verifies its NO POTENTIAL chains with ref_enc           -> b5_cegar.log, b5_cegar_big.log
  b6_census.py, b6_pairs.py   B6: tight-word census at rung 3 (all GP), and the words 3 3 x 3 3 / 3 3 x 3 2              -> b6.log
Drivers: run_b1.sh, run_extra.sh, run_extra2.sh, run_extra3.sh, run_extra4.sh (the order in which the long runs were made).
Typical: python3 b0_selftest.py; python3 b1_middle_law.py allgp 6 5 0; python3 b2_j2j.py table 6; python3 b2_j2j.py twosets 10;
         python3 b3_registers.py; python3 b4_chain.py && python3 b4_registers.py && python3 b4_labels.py;
         python3 b5_rung3_law.py 6 1 11; python3 b5_cegar_check.py <package>/B-computations/code r3-S9
