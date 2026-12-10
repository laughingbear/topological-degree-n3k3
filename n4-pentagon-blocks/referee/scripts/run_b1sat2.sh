#!/bin/bash
cd /home/claude/review
while ! grep -q B1SATDONE logs/b1_gp_sat.log; do sleep 5; done
for a in "10 6" "12 10" "12 11" "14 26" "15 30" "14 21" "15 21" "15 22"; do timeout 3600 python3 gpsat.py stair $a || echo "stair $a TIMEOUT"; done
for V in 8 9 10 11 12 13 14; do for d in 4 5 6; do timeout 3600 python3 gpsat.py stair $V $((V-d)) 1 3; done; done
# block 1 (rows 4..6) for V=11..14: bound V-6
for V in 11 12 13 14; do timeout 3600 python3 gpsat.py stair $V $((V-6)) 4 6; timeout 3600 python3 gpsat.py stair $V $((V-7)) 4 6; timeout 3600 python3 gpsat.py stair $V $((V-8)) 4 6; done
echo B1SAT2DONE
