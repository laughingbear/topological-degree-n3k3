Batch-15 referee code and logs (2026-12-12). Report: REPORT-batch15-referee-2026-12-12.md (shipped next to this zip).

Runs from the unpacked zip in any folder (python3 with numpy and scipy >= 1.9; exact arithmetic uses fractions):
    sh run_all.sh            (about 35 min on 2 cores; the slow item-8 cutting-plane run is commented out; logs go to out/)
or the single command lines listed in run_all.sh (every script also accepts being started from another directory: paths are
resolved against the zip root).

Layout
  code/lib15.py           OWN library: exact chirotope and genericity; the 2D-model pairs (alpha, iota) from the Cramer dependence;
                          an R^4 ground-truth recount (check_4d); exact Gordan certificates and exact realisations (class Flip);
                          the hitting-set flip tree; an exact greedy and a big-M MILP for lower bounds; combinatorial cutting
                          planes for Phi_true; a solver-free DFS re-check; OWN parity LP with an exact feasible eta (lower bound)
                          and an exact dual vector (upper bound, independent of Proposition R and of the game).
  code/t0_model_check.py  item 2(c): pair formula == R^4 count, pair by pair, and == context model2d.pair_table
  code/item1_paths.py     items 1 and 4: game (oracle DP) on path / reversal / mirror / both, U0, isolated B3, own Phi_P both sides
  code/item2_flip.py      items 2(b) and 8(a): brute-force flip enumeration and the flip tree
  code/item2_certs.py     item 2(b): compact certificate files (flip set + support) and a re-check that uses no LP solver
  code/item2c_control.py  item 2(c): Theorem C positive control via context planar_data; perturbed/random maps; near-tight controls
  code/item5_mutation.py  item 5: port-free B2/B4 -> B3 mutations, reviewed DP
  code/item6_peel.py      item 6: peeling numbers (game(P), game(P'), U0, isolated B3, shared X(1,t)) at both ends
  code/item8_phitrue.py   item 8(a): EXACT Phi_true (MILP/greedy lower bound + cutting planes + solver-free DFS)
  code/search_tight.py    helper for 2(c): hill-climb for a tight control with U > k^2 (found none; see report)
  oracle/                 the reviewed batch-10/14 game DP and tables (rlib10.py, item3_game_vs_lp.py, own_*_table.json) and
                          context/referee-batch4-model2d.py (as model2d.py); used only where the prompt allows an oracle
  inputs/                 copies of the package's path files (p404/out, p398/out, p401/out) used by the scripts
  out/                    my logs and json outputs (the report quotes these)
