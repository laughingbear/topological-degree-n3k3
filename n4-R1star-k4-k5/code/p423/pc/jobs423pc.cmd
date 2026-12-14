# P423 N = 12 on Bear's PC (Claude Science python kernel, 4 cores, python 3.10.12, python-sat 1.9.dev27), cwd = work/p423/
# (holds b422.py, t423.py, t423b.py, p420/lib420.py copied from the cloud p422/ folder, sha256-checked: see prereg)
# t423p1.py and t423c.py were made from t423.py and t423b.py by a fixed text substitution (diffs in diff_*.txt)
python sup423.py      # 05:54:18 UTC; runs: python t423p1.py 12 (phase 1 again), then python t423c.py 12 4 R, R = 0..3, in parallel,
                      # each restarted up to 7 times; log out/sup423.log; per part out/t423c_12_partR.{log,jsonl,stderr}
