#!/bin/bash
# Referee extras, part 3 (out of sample; beyond what was asked).
cd "$(dirname "$0")"
timeout 2400 python3 a_rung3_direct.py 16 >> a_rung3_direct.log 2>&1 || echo "TIMEOUT V=16" >> a_rung3_direct.log
for a in "12 3" "8 6" "10 4" "6 8"; do set -- $a; timeout 1500 python3 b1_middle_law.py allgp $1 $2 0 >> b1_extra.log 2>&1 || echo "TIMEOUT/FAIL allgp $1 $2 0" >> b1_extra.log; done
echo DONE3 >> b1_extra.log
