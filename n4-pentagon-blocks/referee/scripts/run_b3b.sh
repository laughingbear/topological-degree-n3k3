#!/bin/bash
cd /home/claude/review
while ! grep -q B3DONE logs/b3_own_sat.log; do sleep 5; done
for a in "cyc 7 7 10 --dump" "cyc 7 7 11" "cyc 7 7 12" "cyc 7 8 13" "cyc 7 8 14"; do timeout 5400 python3 gpsat.py $a || echo "$a TIMEOUT"; done
cd /home/claude/pkg/batch-review-2026-12-09/code
for a in "7 1 3 win" "7 1 4 win" "7 2 5 win" "7 2 6 win" "7 3 6 win" "7 3 7 win" "7 4 8 win" "7 4 9 win" "7 5 9 win" "7 5 10 win" "7 3 3 cyc" "7 3 4 cyc" "7 4 6 cyc" "7 4 7 cyc" "7 5 6 cyc" "7 6 9 cyc" "7 6 10 cyc" "7 7 10 cyc" "7 7 11 cyc" "7 6 11 win" "7 6 12 win" "7 5 7 cyc"; do timeout 3600 python3 p320_cyclic_sat.py $a || echo "p320 $a TIMEOUT"; done
echo B3BDONE
