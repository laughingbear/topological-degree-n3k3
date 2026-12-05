# Referee code and logs — cold review of the gluing bundle (2026-12-04)

Everything here was written by the referee. `BUNDLE` = the unpacked `gluing-review-2026-12-04/` folder. Python 3.12, `python-sat`, `numpy`.
The referee's encoder (`ref_enc.py`) shares no code with the bundle's `tp.py`.

| file | what it does | task |
|---|---|---|
| `ref_enc.py` | independent encoder: brackets as an alternating function (cycle parity), (R), GP generated from the general Grassmann–Plücker sum, families T, T′, T″, slots, explicit evaluator of S, two maximisers (RC2 MaxSAT; totalizer descent with CaDiCaL 1.5.3) | all |
| `t1_conventions.py BUNDLE` | tp.py vs referee: relations hold on real acyclic chirotopes; GP clause sets reorientation-invariant in the code's convention, (R) not; twist = (−1)^{\|T∩N\|}; slot sums agree by evaluation; clause-set equality for T, T′ (RINF=1), T″ (DROP); shift = relabelling + reorientation at the seam | 1, 2, 3 |
| `t1_gl.py BUNDLE out.jsonl "V:a,b\|c,d"…` (`run_gl.sh`) | Gluing Lemma tests: max_T(U) (two encoders), Σ max_T′, Σ max_T″, per-piece twisted maxima over T(U), split identity, χ^D ∈ T′/T″ | 1 |
| `summarize_gl.py` | table of the above | 1 |
| `t2_maxima.py` | exact max_T, max_T′ of blocks, shifted blocks, other internal orders | 2 |
| `t2_cover_brute.py` | coverage of the levelled covers by brute-force enumeration of φ (no SAT), exact FIX histogram | 2, 3 |
| `ref_chain.py`, `t2_bundle_tables.py`, `t2_chain.py` | referee step/end models; B3′/B4′ chains re-verified with referee tables, compared entry by entry with the bundle's RINF=1 tables | 2 |
| `t3_tables.py` | the 8 defect-chain tables per case from the referee's encoder (other solver, other V, other step position) vs the bundle's; all-lengths check re-done by brute force to n = 200 + period certificate, charges (1,1), (0,0), (1,0), (0,1) | 3 |
| `t3_direct.py` | direct max_T″(B; D) for **every** D ⊆ arc (exhaustive), compared with the word-by-word chain bound, the claimed bound and max_T′ | 3 |
| `t3_p139.py` | reproduces p139a-type numbers; twisted = untwisted in T″ | 3 |
| `t4_fixrange.py BUNDLE` | full FIX scan (−n_slots..n_slots) for the three shapes | 4 |
| `t4_forktest.py BUNDLE` | the bundle's `find_bits_capped` (source taken verbatim) run with stub searches: crash, kill, segfault, timeout, race at the cap, big payload, orphan | 4 |

`logs/` holds every output quoted in the report (`rerun_*` = the bundle's own scripts rerun by the referee with the README commands).
One early run of `t3_tables.py` had a bug of the referee's own (a totalizer used to bound a count from below); it was fixed before any result
quoted in the report was produced.
