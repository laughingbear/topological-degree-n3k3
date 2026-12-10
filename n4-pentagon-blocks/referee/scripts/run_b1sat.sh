#!/bin/bash
cd /home/claude/review
# block 0 (rows 1..3) alone: bound V-3  => V-2 must be UNSAT
for V in 8 9 10 11 12 13 14; do timeout 3600 python3 gpsat.py stair $V $((V-3)) 1 3; timeout 3600 python3 gpsat.py stair $V $((V-2)) 1 3 || echo "block V=$V TIMEOUT"; done
# whole staircase: U(V)+1 must be UNSAT ; also locate the GP maximum
for V in 10 11 12 13; do U=$(( (V-4)*(V+1)/6 )); timeout 3600 python3 gpsat.py stair $V $((U+1)) || echo "stair V=$V TIMEOUT"; done
for a in "10 7" "10 8" "10 9" "11 10" "11 11" "11 12" "12 12" "12 13" "12 14" "13 15" "13 16" "13 17"; do timeout 3600 python3 gpsat.py stair $a || echo "stair $a TIMEOUT"; done
echo B1SATDONE
