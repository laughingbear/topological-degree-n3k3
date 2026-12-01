Referee package for review-adjacent-2026-12-01 (independent code and outputs)
REPORT.md        the report
core.py          exact integer code written from CLAIMS.md section 0: fan (W) by Cramer's rule, a separate Fraction implementation,
                 test-vector degree, tabulation of all 2^V twists of a map, map generators
beta_own.py      my own beta (DP + joint brute force);  shapes.py  Theorem Q shapes
t0_sanity.py     my implementations agree; (A1) for all orderings; S = deg C - deg C^(N)
t1_lemmas.py     Lemma M, beta, Lemma B              usage: t1_lemmas.py <authors code dir> <seconds>
t2_thms.py       Theorems P', A, Q, identity, steps  usage: t2_thms.py <seed> <seconds> <V,V,...>
t3_hill.py       hill-climbing against Theorems A, Q usage: t3_hill.py A|Q <seed> <seconds per V> <V,...>
t4_sharp.py      Theorem Q hypothesis violated (real maps);  t9_sharp_pattern.py <survey dir>  same at pattern level
t5_v5.py         Theorem A fails at V = 5;  t10_witness.py  explicit witnesses
t6_survey.py     section 6 from the survey logs      usage: t6_survey.py <survey dir>
t7_conjR.py      Conjecture R on real maps;  t8_pattern.py <authors code dir> cap|R  pattern-level probes (uses the authors' pat.py)
run_authors.py   runs an authors' script unchanged;  out/authors_rerun/ = those outputs
out/             all outputs quoted in the report
