# P429 (Opus 5.5, 2026-12-13, cloud container, Claude Science bash kernels, 2 cores; python 3.13, python-sat 1.9.dev27 cadical195)
# REF = the batch-20 referee's code/ from referee-batch20-2026-12-13.zip (sha256 1ad73e91...705c), unchanged. cwd = results/p429.
export REF=<unzipped referee-batch20/code>
# control (N = 12): 
python size429.py 12 stop 26 45 > ctl_stop12.log
for u in 41 40 39 38 37; do python size429.py 12 level $u 300 ctl_levels12.jsonl; done
# VOID (NOTE 1): python size429.py 14 stop 37 55  (wrong range; logs void_*)
# Stage A + B (17:03 UTC):
python size429.py 14 stop 37 66 > stop14.log
#   then levels from 61 down in pairs (u, u-1) in parallel, cap 900 s:  python size429.py 14 level u 900 levels14.jsonl   (u = 61..50 finished)
#   levels 49/48 ran 17 min without output (cap not enforced: CaDiCaL has no interrupt; err14.txt); cancelled (NOTE 2)
# NOTE 2 rerun with per-model cap check (size429.py v4), 17:33 UTC:
python size429.py 14 level 49 900 levels14.jsonl & python size429.py 14 level 48 900 levels14.jsonl & wait
python size429.py 14 level 47 900 levels14.jsonl & python size429.py 14 level 46 900 levels14.jsonl & wait
# Stage C: summary + extrapolation in a python cell -> sum429.txt (the code is in the Claude Science run record; the estimate's
#   assumed ratios are printed in sum429.txt)
