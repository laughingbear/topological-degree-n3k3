2026-12-14T14:26:48Z  cd p442 && python3 t1c_block.py 40 > logs/t1c_block.log 2>&1   
2026-12-14T14:26:48Z  cd p442 && python3 t1b_step.py /home/claude/p442_pkg/p442-package/code/p441x/p441/starts441.json 8,9,10 4421 14 out/t1b.jsonl > logs/t1b_step.log 2>&1   
2026-12-14T14:26:55Z  cd p442 && PYTHONPATH=. python3 t1c_block.py 40 > logs/t1c_block.log 2>&1   (rerun: first two launches died on import, no output)
2026-12-14T14:27:19Z  cd p442 && PYTHONPATH=. python3 t1b_step.py /home/claude/p442_pkg/p442-package/code/p441x/p441/starts441.json 8,9,10 4421 14 out/t1b.jsonl > logs/t1b_step.log 2>&1   
2026-12-14T14:28:07Z  cd p442 && PYTHONPATH=. python3 t1c_block.py 40 > logs/t1c_block.log 2>&1   (rerun after fix: Joint with k=0 had no GP clauses; first log overwritten, its brute-force line was invalid)
2026-12-14T14:28:10Z  cd p442 && PYTHONPATH=. python3 anat69.py inputs/viol69.json 9 out/anat69.jsonl > logs/anat69.log 2>&1   
2026-12-14T14:29:02Z  cd p442 && PYTHONPATH=. python3 t2a_validate.py inputs/viol69.json out/t1b.jsonl 24 > logs/t2a_validate.log 2>&1   
2026-12-14T14:30:01Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 7 120 out/cmaxsat_N7.jsonl > logs/cmaxsat_N7.log 2>&1   
2026-12-14T14:30:01Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 8 120 out/cmaxsat_N8.jsonl > logs/cmaxsat_N8.log 2>&1   
2026-12-14T14:30:52Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 8 120 out/cmaxsat_N8_dx1.jsonl dx=1 amin=5 > logs/cmaxsat_N8_dx1.log 2>&1   positive control
2026-12-14T14:30:52Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 9 300 out/cmaxsat_N9.jsonl > logs/cmaxsat_N9.log 2>&1   
2026-12-14T14:30:53Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 9 300 out/cmaxsat_N9_dx1.jsonl dx=1 amin=6 > logs/cmaxsat_N9_dx1.log 2>&1   positive control
2026-12-14T14:31:05Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 10 600 out/cmaxsat_N10.jsonl > logs/cmaxsat_N10.log 2>&1   
2026-12-14T14:31:09Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 11 600 out/cmaxsat_N11.jsonl > logs/cmaxsat_N11.log 2>&1   timed probe
2026-12-14T14:32:27Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 12 1500 out/cmaxsat_N12.jsonl > logs/cmaxsat_N12.log 2>&1   timed probe, background
2026-12-14T14:32:27Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 10 300 out/cmaxsat_N10_dx1.jsonl dx=1 amin=7 > logs/cmaxsat_N10_dx1.log 2>&1   positive control
2026-12-14T14:32:34Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 11 300 out/cmaxsat_N11_dx1.jsonl dx=1 amin=8 > logs/cmaxsat_N11_dx1.log 2>&1   positive control
2026-12-14T14:33:24Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 9 QB 0 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N9_QB.log 2>&1   
2026-12-14T14:33:25Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 9 QL 7 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N9_QL7.log 2>&1   
2026-12-14T14:33:26Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 9 QL 8 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N9_QL8.log 2>&1   
2026-12-14T14:33:26Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 9 QL 9 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N9_QL9.log 2>&1   
2026-12-14T14:33:27Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 9 QL 10 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N9_QL10.log 2>&1   
2026-12-14T14:33:28Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 9 QL 11 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N9_QL11.log 2>&1   
2026-12-14T14:33:29Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 10 QB 0 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N10_QB.log 2>&1   
2026-12-14T14:33:31Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 10 QL 8 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N10_QL8.log 2>&1   
2026-12-14T14:33:37Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 10 QL 9 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N10_QL9.log 2>&1   
2026-12-14T14:33:39Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 10 QL 10 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N10_QL10.log 2>&1   
2026-12-14T14:33:40Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 10 QL 11 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N10_QL11.log 2>&1   
2026-12-14T14:33:42Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 10 QL 12 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N10_QL12.log 2>&1   
2026-12-14T14:33:43Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 10 QL 13 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N10_QL13.log 2>&1   
2026-12-14T14:34:31Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 13 3000 out/cmaxsat_N13.jsonl > logs/cmaxsat_N13.log 2>&1   PH1 background
2026-12-14T14:34:31Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 14 6000 out/cmaxsat_N14.jsonl > logs/cmaxsat_N14.log 2>&1   PH1 background
2026-12-14T14:34:55Z  cd p442 && PYTHONPATH=. python3 profile442.py 8 out/profile_N8.jsonl > logs/profile_N8.log 2>&1   
2026-12-14T14:34:57Z  cd p442 && PYTHONPATH=. python3 profile442.py 9 out/profile_N9.jsonl > logs/profile_N9.log 2>&1   
2026-12-14T14:35:21Z  cd p442 && PYTHONPATH=. python3 profile442.py 10 out/profile_N10.jsonl bmin=5 > logs/profile_N10.log 2>&1 ; PYTHONPATH=. python3 profile442.py 11 out/profile_N11.jsonl bmin=6 > logs/profile_N11.log 2>&1   PH3 background
2026-12-14T14:43:59Z  # stopped cmaxsat N=14 by pid after its QB line (QL a=12 was in progress, no verdict): core needed for PH2; N=14 QL left for a PC run
2026-12-14T14:43:59Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 11 QB 0 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N11_QB.log 2>&1   PH2 background chain
2026-12-14T14:43:59Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 11 QL 9 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N11_QL9.log 2>&1   PH2 background chain
2026-12-14T14:43:59Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 11 QL 10 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N11_QL10.log 2>&1   PH2 background chain
2026-12-14T14:43:59Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 11 QL 11 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N11_QL11.log 2>&1   PH2 background chain
2026-12-14T14:43:59Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 11 QL 12 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N11_QL12.log 2>&1   PH2 background chain
2026-12-14T14:43:59Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 11 QL 13 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N11_QL13.log 2>&1   PH2 background chain
2026-12-14T14:43:59Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 11 QL 14 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N11_QL14.log 2>&1   PH2 background chain
2026-12-14T14:43:59Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 11 QL 15 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N11_QL15.log 2>&1   PH2 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 14 5400 out/cmaxsat_N14_QL.jsonl only=QL > logs/cmaxsat_N14_QL.log 2>&1   PH1 N=14 QL restart, background
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 core442.py 9 out/core_N9.jsonl > logs/core_N9.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QB 0 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N12_QB.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 10 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N12_QL10.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 11 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N12_QL11.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 12 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N12_QL12.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 13 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N12_QL13.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 14 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N12_QL14.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 15 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N12_QL15.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 16 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N12_QL16.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 17 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N12_QL17.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 core442.py 10 out/core_N10.jsonl > logs/core_N10.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:47:18Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QB 0 out/xc drat=/home/claude/drat-trim/drat-trim > logs/xc_N13_QB.log 2>&1   PH5/PH2/PH6 background chain
2026-12-14T14:48:00Z  # stopped cmaxsat N=14 only=QL by pid (no verdict yet), see NOTE 3
2026-12-14T14:48:00Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 14 QB 0 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N14_QB.log 2>&1   PH8 background chain
2026-12-14T14:48:00Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 15 7200 out/cmaxsat_N15_QB.jsonl only=QB > logs/cmaxsat_N15_QB.log 2>&1   PH8 background chain
2026-12-14T14:50:36Z  # stopped the PH5/PH2/PH6 chain by pid during xcheck N=12 QB (minisat22 would dominate the time); relaunched with solvers=glucose4
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QB 0 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N12_QB.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 10 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N12_QL10.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 11 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N12_QL11.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 12 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N12_QL12.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 13 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N12_QL13.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 14 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N12_QL14.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 15 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N12_QL15.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 16 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N12_QL16.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 12 QL 17 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N12_QL17.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 core442.py 10 out/core_N10.jsonl > logs/core_N10.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QB 0 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N13_QB.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:36Z  cd p442 && PYTHONPATH=. python3 core442.py 11 out/core_N11.jsonl > logs/core_N11.log 2>&1   PH2/PH5/PH6 background chain (relaunch)
2026-12-14T14:50:41Z  cd p442 && PYTHONPATH=. python3 anat69.py inputs/core_N9_masks.json 9 out/anat_core_N9.jsonl > logs/anat_core_N9.log 2>&1   
2026-12-14T15:11:38Z  cd p442 && PYTHONPATH=. while kill -0 1412 2>/dev/null; do sleep 5; done   positive controls QB dx=1 at N = 12, 13, 14 (background, behind the core split)
2026-12-14T15:11:38Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 12 1800 out/cmaxsat_N12_dx1_QB.jsonl only=QB dx=1 > logs/cmaxsat_N12_dx1_QB.log 2>&1   positive controls QB dx=1 at N = 12, 13, 14 (background, behind the core split)
2026-12-14T15:11:38Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 13 1800 out/cmaxsat_N13_dx1_QB.jsonl only=QB dx=1 > logs/cmaxsat_N13_dx1_QB.log 2>&1   positive controls QB dx=1 at N = 12, 13, 14 (background, behind the core split)
2026-12-14T15:11:38Z  cd p442 && PYTHONPATH=. python3 cmaxsat.py 14 1800 out/cmaxsat_N14_dx1_QB.jsonl only=QB dx=1 > logs/cmaxsat_N14_dx1_QB.log 2>&1   positive controls QB dx=1 at N = 12, 13, 14 (background, behind the core split)
2026-12-14T15:23:42Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QL 13 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N13_QL13.log 2>&1   PH9 background chain (easy queries first, then a = 12, 11)
2026-12-14T15:23:42Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QL 14 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N13_QL14.log 2>&1   PH9 background chain (easy queries first, then a = 12, 11)
2026-12-14T15:23:42Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QL 15 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N13_QL15.log 2>&1   PH9 background chain (easy queries first, then a = 12, 11)
2026-12-14T15:23:42Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QL 16 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N13_QL16.log 2>&1   PH9 background chain (easy queries first, then a = 12, 11)
2026-12-14T15:23:42Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QL 17 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N13_QL17.log 2>&1   PH9 background chain (easy queries first, then a = 12, 11)
2026-12-14T15:23:42Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QL 18 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N13_QL18.log 2>&1   PH9 background chain (easy queries first, then a = 12, 11)
2026-12-14T15:23:42Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QL 19 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N13_QL19.log 2>&1   PH9 background chain (easy queries first, then a = 12, 11)
2026-12-14T15:23:42Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QL 12 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N13_QL12.log 2>&1   PH9 background chain (easy queries first, then a = 12, 11)
2026-12-14T15:23:42Z  cd p442 && PYTHONPATH=. python3 xcheck442.py 13 QL 11 out/xc drat=/home/claude/drat-trim/drat-trim solvers=glucose4 > logs/xc_N13_QL11.log 2>&1   PH9 background chain (easy queries first, then a = 12, 11)
2026-12-14T16:00:26Z  # stopped cmaxsat N=15 only=QB by pid after ~45 CPU-min, no verdict (goes to the PC bundle)
2026-12-14T16:01:05Z  # stopped the PH9 chain by pid during the drat-trim check of N=13 QL a=12 (not verified); a=11 not started
