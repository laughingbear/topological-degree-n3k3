Referee batch 14 (2026-12-11) -- own code, logs and certificates.  Report: REPORT-batch14-referee-2026-12-11.md

Run (any folder):   unzip referee-batch14-2026-12-11.zip; cd referee-batch14-2026-12-11
                    sh run_all.sh /path/to/batch14-review-2026-12-11            (about 15 min, 2 cores)
                    sh run_all.sh /path/to/batch14-review-2026-12-11 OUTDIR --search   (adds the time-limited searches, ~60 min)
Needs python3 + numpy + scipy (>= 1.9).  The package folder is read; its setup.sh is run once to make PKG/run (for the oracles).

Own library (no project code imported; only the two reviewed tables are read):
  ownlib.py        exact integer signs from coordinates, faces/cycles/ports/H names from the SET definitions of CLAIMS 0,
                   sharing, labels, exact game by min-plus elimination (two orders), U0, brute force for tiny k
  endlaws.py       runs, e_R, isolated B3 positions, the D / X / L end laws (definitions in the report, section 4)
  oracle.py        thin wrapper around the REVIEWED batch-10 DP (code/ref10) -- used only as an oracle
Items:
  item1_reversal.py      item 1 (a) own 6-label enumeration (23,808) + realisation closure + mirror; (b) derived name map, tables;
                         (c) 16,560 states x 2 eps (coordinates reversed where present)                 -> logs/item1_reversal.log
  item2_parity_law.py    exhaustive parity law of both tables                                           -> logs/item2_parity_law.log
  item2_peel.py          Lemma 2: structure, identity, own R1, gaps, parity of optima, Lemma 2+ forms  -> logs/item2_peel*.log
  cmp_peel.py            own peel values vs the shipped peel395 rows                                    -> logs/cmp_peel.log (in run_all)
  item3_stored.py        every stored walk state: exact signs, own U0 / game / reviewed DP, exact392   -> logs/item3_stored.log
  search.py, run_searches.sh, item2_lib.py   own adversarial searches (game, X, odd gap)             -> logs/search/
  item45_ends_loc.py     items 4, 5, 6a, 6c: end laws vs shipped, locations, structural lemma, check_ce391 -> logs/item45_ends_loc.log
  item6_walk_numbers.py  walk numbers straight from the shipped json                                   -> logs/item6_walk_numbers.log
  item6c_onedir.py       one-direction games with free singletons                                       -> logs/item6c_onedir.log
  item8_check.py         Lemma 2+ (mu_2 needed; exact form at k = 9, 10)                                -> logs/item8_check.log
The k = 9 counterexample (game +1, parity LP 82 = k^2 + 1):
  certificates/kill_k9_game1_3dec.json   9 real paths, N = 20, 3-decimal coordinates (decimal-exact signs)
  kill_verify.py         from the search hits: four game methods (own x2, reviewed DP, MILP), rounding, reversal
  kill_check_cert.py     stand-alone check of the certificate file                                     -> logs/kill_check_cert.log
  authors_route_check.py the AUTHORS' own kill check (run inside PKG/run)                             -> logs/authors_route_check_k9_3dec.log
  lp_cert.py             own parity LP + exact feasible eta (objective 82) + sanity vs reviewed parity_lp -> logs/lp_cert_k9.log/json
  kill_lp.py             reviewed parity_lp on the certificate                                         -> logs/kill_lp_k9.log
  kill_shrink.py         deleting any two vectors (certificates 0-2) gives game <= 0                    -> logs/kill_shrink.log
  certificates/seeds_k8_from_k9_kills.json   k = 8 seeds (two vectors deleted, game 0 / -1)
logs/ holds the logs of the runs quoted in the report (the searches are time-limited; a rerun gives different walks).
