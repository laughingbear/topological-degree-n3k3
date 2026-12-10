#!/bin/bash
cd /home/claude/review
for a in "win 7 1 3" "win 7 1 4" "win 7 2 5" "win 7 2 6" "win 7 3 6" "win 7 3 7" "win 7 4 8" "win 7 4 9" "win 7 5 9" "win 7 5 10" "cyc 7 3 3" "cyc 7 3 4" "cyc 7 4 6" "cyc 7 4 7" "cyc 7 5 6" "cyc 7 5 7" "cyc 7 6 9" "cyc 7 6 10" "win 7 6 11" "win 7 6 12" "cyc 7 7 9" "cyc 7 7 10" "cyc 7 8 12" "cyc 7 8 13"; do
  timeout 3600 python3 gpsat.py $a || echo "$a: TIMEOUT/ERR"
done
echo B3DONE
