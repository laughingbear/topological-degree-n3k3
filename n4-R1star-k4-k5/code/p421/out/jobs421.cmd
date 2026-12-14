20:0x PT cell 1: write code/lib421.py; timed probe: lib421.analyse(8, s) on lines[:300:3] of referee out/n8_part0.txt (100 chirotopes)
cell 2: Pool(2).map(lib421.analyse(8, s)) over all 28,985 lines of referee out/n8_part0.txt + n8_part1.txt -> out/n8_analyse.json
cell 2b (cell 2 crashed at once: PicklingError, nothing computed): same job via lib421.analyse8
cell 3: tabulate out/n8_analyse.json -> out/n8_tables.log
cell 4: detail listing of all gadgets on the 11 tight N=8 chirotopes -> out/n8_tight11.log
cell 5: run421b.light on N=7 U>=7 (808, referee out/n7_U7.txt), 5 kill paths, 3 violators (+ exact LP via lib18.lp_value_exact); timing probes on one k=5, one k=6 sample -> out/small_sets.log
cell 5b: cell 5 stopped at a NameError after the N=7 lines (Fr not imported); rest of cell 5 rerun, log appended
cell 6: Pool(2) run421b.light_lp on all stored structures with N<=12 (568), run421b.light on N>=14 (45: 40 k6 samples, K6, game2 k7/k8, s911, s913), minors on -> out/stored.json, out/stored.log
cell 6b: cell 6 crashed after 38 s in lib18.lp_max (a stored structure with no positive 4-set: empty LP), nothing written; light_lp2 guards P == 0; same job
cell 6c: cell 6b computed out/stored.json, then stopped at a NameError in the tabulation; tabulation only -> out/stored.log
cell 7 (fresh kernel): Pool(2).map(climb421.climb, [(4211,P,10,240,tight k4 starts), (4212,I,10,240,same), (4213,P,12,240,tight k5 starts), (4214,I,9,240,random)]) -> out/climb421.json, out/climb421.log
cell 8: canonical local patterns of all gadgets: N=8 set every 5th chirotope (5,797), all stored N=10 structures (287) -> out/patterns.log
cell 9 (PH5): gen421.gen_job on the 568 stored structures with N<=12 (serial, shared kernel; the climb uses the pool) -> out/gen_stored.json, out/gen.log
cell 10 (PH6): dend421.dend serial on N=7 (808) and stored N<=10 (288) -> out/dend_small.json, out/dend.log
cell 11 (PH6): Pool(2).map(dend421.dend) on the 28,985 N=8 chirotopes and the 280 stored N=12 structures -> out/dend_n8.json, out/dend_n12.json, out/dend.log (appended)
cell 12 (fresh kernel): exact recheck of the 3 (I2) violation candidates of climb seed 4212 (out/climb421.json): chirotope from integer points, nu, minors, exact LP, (D-end), general dual -> out/I2_violators.log
cell 13 (PH7, fresh kernel): Pool(2).map(climbD421.climb, [(4215, 10, 240, starts k4 with U>B + I2 violators), (4216, 9, 240, 9-vertex prefixes of the same starts)]) -> out/climbD421.json, out/climbD421.log; candidates re-decided by dend421.dend
cell 14 (PH4 controls): sat421.enumerate_models(5,0), (6,0), (7,7), (8,10 -> out/sat_n8.txt); set comparison of out/sat_n8.txt with the referee N=8 list; sat421.enumerate_tables(8,10) -> out/sat.log
cell 15 (PH4): sat421.enumerate_models(9, 13 -> out/sat_n9.txt, cap 400000); sat421.enumerate_tables(9, 13); sat421.enumerate_tables(10, 17, seconds=120) -> out/sat.log (appended)
cell 15 was CANCELLED by me after 622 s: the chirotope-level enumeration at N=9, K=13 passed 200,000 models and slows down (blocking clauses); partial file out/sat_n9.txt renamed sat_n9_PARTIAL.txt. cell 16: table-level enumeration sat421.enumerate_tables(9, 13, seconds=150), (10, 17, seconds=200) -> out/sat.log (appended), out/sat_tables.json
cell 17 (PH4 checks a-c + probe): tables of sat_n9_PARTIAL.txt vs the 2,639; lib421 grid packing on random 300 (seed 421); N=8 table route vs the 152 grid-fail chirotopes; stored N=10 tables vs the 49,147; TableSolver probe on 20 failing N=10 tables (seed 421) -> out/sat.log (appended)
cell 18 (PH4 tier ii/iii): sat421.TableSolver(10).chirotopes(t) for all 793 failing tables (no cap) -> out/n10_hard.txt; Pool(2).map(tier421.certify) -> out/n10_hard.json; out/sat.log (appended)
cell 19 (cross-check, labelled in NOTE 7 as it starts): sat421.py got a `card` parameter (default unchanged = totalizer; edited while cell 18 ran, same results path); sat421.enumerate_tables(9, 13, solver=glucose4, card=seqcounter), (10, 17, solver=glucose4, card=seqcounter); set comparison with cell 16 -> out/sat.log (appended)
cell 20 (fresh kernel; labelled in NOTE 7): the N=10 (P_pack) counterexample from out/n10_hard.json: referee pack18.gadgets (source exec), table, exact LP, gen421, dend421, numeric realisation attempt (scipy, seeds 0..39, exact integer recheck) -> out/ppack_counterexample.log
cell 21 (PH8): cegar421.run(8), (9), (10) controls against cells 14/16; cegar421.run(11, seconds=600) -> out/cegar.log, out/cegar_n11.json
cell 22 (PH8): N=11: sat421.TableSolver(11).chirotopes on the 22 hard tables -> out/n11_hard.txt, Pool(2) tier421.certify -> out/n11_hard.json; cegar421.run(12, seconds=900) -> out/cegar_n12.json; out/cegar.log (appended)
cell 22 was CANCELLED by me at 227 s (N=12 table-level run: 4,345 hard tables at 120 s); N=11 part of it completed and is in out/cegar.log, n11_hard.*. cell 23 (PH9, fresh kernel): cegar2_421.run(8), (10), (11) controls; cegar2_421.run(12, seconds=900, state_path=out/cegar2_n12.json) -> out/cegar2.log
