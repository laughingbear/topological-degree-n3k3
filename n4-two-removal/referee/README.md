# referee/ — scripts and outputs of the review of review-t2-2026-11-28.zip

Everything here was written by the referee. `ref_core.py` and `ref_sat.py` were written from CLAIMS.md sections 0/0b
before `ours/` was opened; nothing is imported from `ours/` except in the two scripts marked (comparison).
Run with `python3 -I script.py [args]`; ARCH = unpacked archive. Needs numpy, python-sat (solver backends only), mpmath.

| file | what it does | output |
|---|---|---|
| ref_core.py | exact (int/Fraction) facets, eps_G, deg by generic u, M_4(v), deg after removing vertices, c_j, a_j, pair costs, linking numbers on S^3 | – |
| ref_sat.py | own SAT encoder: GP relations as blocking clauses, hand-written two-sided totalizer, modes none/ge/adj/view/all/single/winW/sum/greedy | – |
| t01_definitions.py | u-independence, M_4 at every vertex, deg = +lk/2 for V, V−1, V−2 vertices, cyclic-order sign rule | out_t01_definitions.txt |
| t02_claim5.py ARCH/data | exact evaluation of data/map_*.json | out_t02_claim5.txt |
| t03_encoder_validation.py ARCH/data | own encoder vs exact degrees on real maps (chirotope fixed by assumptions) | out_t03_encoder_validation.txt |
| t04_run.py | SAT driver; logs log_small.txt, log_p1..p4.txt (Glucose 4), log_cd195.txt (CaDiCaL 1.9.5 sample) | log_*.txt |
| t05_check_ours_encoder.py ARCH/ours ARCH/data | (comparison) instruments ours/t2enc.py: variable numbering, eps vs exact, semantics on real maps | out_t05_check_ours_encoder.txt |
| t06_claims_1_6_7_paper.py ARCH/data | exact tests: Lemma A, flux formula, path reformulation, paper items 1 and 3; exact re-check of the 116 stored cost tables | out_t06_claims_1_6_7_paper.txt |
| t07_hc_selftest.py | float evaluator of hc.py vs exact code | out_t07_hc_selftest.txt |
| t08_cyclic_optimum.py | paper item 2 with interval-certified signs, V = 7..21 odd | out_t08_cyclic_optimum.txt |
| t09_interval.py ARCH/data | interval argument on exact rational paths | out_t09_interval.txt |
| t10_claim5_sat_on_real_maps.py ARCH/data | own sum/greedy/window encodings vs the real counterexamples | out_t10_claim5_sat_on_real_maps.txt |
| t11_attainment.py | Lemma A attained, claims 2/3 sharp on real maps, V = 7..20 | out_t11_attainment.txt |
| t12_compare_with_ours.py ARCH/ours | (comparison) runs ours/t2enc.py, ours/views.py on a grid, compares with the referee's logs | out_t12_compare_with_ours.txt |
| t13_gale.py | exact facet list of the moment-curve polytopes (also with 1–2 vertices removed), eps rule | out_t13_gale.txt |
| t14_summary.py | collects all own SAT answers | out_sat_summary.txt |
| hc.py, hc_sym.py | attempt to break claim 3 for V = 14..20 (annealing; symmetric maps); every record re-evaluated exactly | hc_log.txt, hc_results.jsonl, hcsym_log.txt, hcsym_results.jsonl |

In the SAT logs "B=b+0" means the claim's threshold (cost ≥ b+1 is asked of the counterexample), "B=b-1" the control.
For mode=sum the threshold is V(V−3)/2 (the label still prints b). p*.out are the raw stdout files of the drivers.
The environment restarted once during the session (15:25 local); interrupted jobs were restarted, which is why some
degree lists in the logs are out of order.
