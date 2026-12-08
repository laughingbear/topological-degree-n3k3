#!/bin/bash
# Referee extras (beyond what was asked): further k / further rungs.
cd "$(dirname "$0")"
python3 b5_rung3_law.py 6 12 16 >> b5.log 2>&1
python3 b5_rung3_law.py 8 1 9 >> b5.log 2>&1
python3 b5_rung3_law.py 10 1 7 >> b5.log 2>&1
python3 b5_rung3_law.py 6 1 9 views >> b5.log 2>&1
python3 b5_rung3_law.py 6 3 7 full 1 >> b5.log 2>&1
python3 b5_rung3_law.py 6 3 7 full 2 >> b5.log 2>&1
for a in "8 6" "8 7" "10 1" "10 2" "10 3" "10 4" "10 5" "10 6" "12 2" "12 3" "12 4" "12 5"; do set -- $a; timeout 3000 python3 b1_middle_law.py FR $1 $2 full >> b1_extra.log 2>&1; done
for a in "8 6" "8 7" "10 3" "10 4" "10 5" "10 6" "12 2" "12 3" "12 4" "12 5"; do set -- $a; timeout 3000 python3 b1_middle_law.py FR $1 $2 p291 >> b1_extra.log 2>&1; done
timeout 3000 python3 b1_middle_law.py allgp 6 7 0 >> b1_extra.log 2>&1
timeout 3000 python3 b1_middle_law.py allgp 10 3 0 >> b1_extra.log 2>&1
echo DONE >> b1_extra.log
