#!/bin/bash
# Referee extras, part 4 (out of sample; beyond what was asked).
cd "$(dirname "$0")"
for a in "6 9" "8 7" "10 5"; do set -- $a; timeout 1200 python3 b1_middle_law.py allgp $1 $2 0 >> b1_extra.log 2>&1 || echo "TIMEOUT/FAIL allgp $1 $2 0 (20 min limit)" >> b1_extra.log; done
timeout 1500 python3 a_rung3_direct.py 18 >> a_rung3_direct.log 2>&1 || echo "TIMEOUT V=18 (25 min limit)" >> a_rung3_direct.log
echo DONE4 >> b1_extra.log
