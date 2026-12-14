# P431 (Opus 5.5, 2026-12-13, cloud container, Claude Science kernels; cwd = this folder; b422.py and p420/lib420.py = P422/P420 code)
# (A) positive control (random vectors, numpy seed 4310) -> ctl_mask.txt, p431a_control.log
python p431a.py 431 60 $(cat ctl_mask.txt)
# (A) the four P428 masks, 18:14 UTC
python p431a.py 431 480 M1 M3 & python p431a.py 432 480 M2 M4     (masks in p431a.log)
# (A) independent integer-determinant check of every hit -> p431a_verify.log (python cell: recompute the mask from the integer vectors)
# (B) controls and N = 10, 18:16 UTC
python p431b.py 6 600 sat6.jsonl ; python p431b.py 8 600 sat8.jsonl ; python p431b.py 10 1800 sat10.jsonl     (summary lines in p431b.log)
# (B) table comparison with the checkerboard -> p431b_tables.log (python cell)
