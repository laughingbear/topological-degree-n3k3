#!/bin/bash
cd /home/claude/ref; A=/home/claude/pkg/review-h3-radon-2026-11-30/code
for a in "12 2" "12 3" "14 2" "14 3" "16 2" "16 3"; do set -- $a; python3 -u authors_cnf_proofs.py $A $1 $2 > out/authorsCNF_proofs_V$1_h$2.txt 2>&1; done
for a in "12 2" "12 3" "14 2" "14 3" "16 2" "16 3" "13 3"; do set -- $a; SOLVER=cd19 python3 -u my_results.py H $1 $2 > out/myH_V$1_h$2_cadical195.txt 2>&1; done
python3 -u authors_cnf_proofs.py $A 12 4 > out/authorsCNF_proofs_V12_h4.txt 2>&1
echo done > out/RUN3_DONE
