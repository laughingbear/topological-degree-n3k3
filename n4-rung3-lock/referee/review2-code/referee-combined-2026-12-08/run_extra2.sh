#!/bin/bash
# Referee extras, part 2 (beyond what was asked).
cd "$(dirname "$0")"
for a in "8 6" "8 7" "10 1" "10 2" "10 3" "10 4" "10 5" "10 6" "12 2" "12 3" "12 4" "12 5"; do set -- $a; timeout 1200 python3 b1_middle_law.py FR $1 $2 full >> b1_extra.log 2>&1 || echo "TIMEOUT FR $1 $2 full" >> b1_extra.log; done
for a in "8 6" "8 7" "10 3" "10 4" "10 5" "10 6" "12 2" "12 3" "12 4" "12 5"; do set -- $a; timeout 1200 python3 b1_middle_law.py FR $1 $2 p291 >> b1_extra.log 2>&1 || echo "TIMEOUT FR $1 $2 p291" >> b1_extra.log; done
python3 b5_rung3_law.py 10 1 6 >> b5.log 2>&1
python3 b5_rung3_law.py 6 1 9 views >> b5.log 2>&1
python3 b5_rung3_law.py 6 3 7 full 1 >> b5.log 2>&1
python3 b5_rung3_law.py 6 3 7 full 2 >> b5.log 2>&1
timeout 1500 python3 b1_middle_law.py allgp 6 7 0 >> b1_extra.log 2>&1 || echo "TIMEOUT allgp 6 7 0" >> b1_extra.log
timeout 1500 python3 b1_middle_law.py allgp 10 3 0 >> b1_extra.log 2>&1 || echo "TIMEOUT allgp 10 3 0" >> b1_extra.log
for V in 10 12 14; do timeout 1500 python3 a_rung3_direct.py $V >> a_rung3_direct.log 2>&1 || echo "TIMEOUT V=$V" >> a_rung3_direct.log; done
echo DONE >> b1_extra.log
