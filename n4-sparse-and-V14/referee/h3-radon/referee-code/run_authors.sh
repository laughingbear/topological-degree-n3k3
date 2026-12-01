#!/bin/bash
# reruns the authors' own scripts unchanged; outputs to ref/out/authors
O=/home/claude/ref/out/authors
cd /home/claude/pkg/review-h3-radon-2026-11-30/code
python3 rad.py > $O/pairs_calibration.txt 2>&1
python3 rad3.py 8 3000 > $O/rad3_V8.txt 2>&1
python3 rad3.py 10 3000 > $O/rad3_V10.txt 2>&1
python3 radctl.py > $O/radctl.txt 2>&1
python3 radctl2.py > $O/radctl2.txt 2>&1
for a in "12 2" "12 3" "14 2" "14 3" "16 2" "12 4" "13 3" "16 3" "13 4" "14 4"; do set -- $a
  python3 radH.py $1 $2 100000 full > $O/H_V$1_h$2.txt 2>&1; done
python3 t3.py > $O/t3.txt 2>&1; python3 t3b.py > $O/t3b.txt 2>&1
echo done > $O/DONE
