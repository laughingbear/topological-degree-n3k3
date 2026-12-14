# P423 cloud runs (Opus 5.5), cwd = cloud p422/ folder (b422.py and p420/lib420.py beside t423.py); python 3 + python-sat (cadical153) + scipy
python t423.py 9      # 05:35 UTC -> out/t423_9.log, out/t423_9_hard.json   (control)
python t423.py 10     # 05:35 UTC -> out/t423_10.log, out/t423_10_hard.json (control; compare P421/P422: 793 hard tables)
python t423.py 11     # 05:38 UTC -> out/t423_11.log, out/t423_11_hard.json
python t423.py 12     # 05:40 UTC, cloud task kvimkr92w -> out/t423_12.log (phase 1 complete 05:51; phase 2 single-threaded
                      #   continues only while the container is awake; this archive holds a SNAPSHOT of that log)
# phase 2 for N = 12 runs on the PC instead: t423p1.py (phase 1 again) and t423c.py (checkpointed t423b.py), 4 parts; see PC jobs file.
