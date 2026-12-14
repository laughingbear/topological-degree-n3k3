# P432 (Opus 5.5, 2026-12-13, Bear's PC, Claude Science kernel, 4 cores; python 3.10, python-sat 1.9.dev27, scipy 1.15.3)
# cwd = p432; b422.py and p420/lib420.py copied from math-lab/p423/final/p423pc (P422/P420 code); p431_sat{8,10}.jsonl = P431 results
# stage 0 (control): python p432.py tables 8 tab8.json; python p432.py run 8 tab8.json 4 R run8.jsonl (R = 0..3); same for 10 -> stage0.log
# stage 2: python p432.py tables 12 tab12.json; python p432.py run 12 tab12.json 4 R run12.jsonl (R = 0..3, parallel) -> stage2.log
#   (a first launch from the wrong folder ran nothing: void_stage2_wrong_cwd.log)
# summary: python cell -> sum432.txt
