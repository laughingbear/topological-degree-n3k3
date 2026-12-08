#!/bin/bash
# Referee B1 driver: all-GP maxima at the record's V (extra=1), at the minimal V (extra=0), and F_R variants.
cd "$(dirname "$0")"
for a in "6 4" "6 5" "8 1" "8 2" "8 3" "6 6" "8 4" "10 1" "10 2" "10 3" "8 5"; do set -- $a; timeout 3000 python3 b1_middle_law.py allgp $1 $2 1 || echo "TIMEOUT/FAIL allgp $1 $2 1"; done
for a in "4 1" "4 2" "4 3" "4 4" "4 5" "6 1" "6 2" "6 3" "6 4" "6 5" "8 1" "8 2" "8 3"; do set -- $a; timeout 3000 python3 b1_middle_law.py allgp $1 $2 0 || echo "TIMEOUT/FAIL allgp $1 $2 0"; done
for v in full p291 views; do for a in "4 1" "4 2" "4 3" "4 4" "4 5" "6 1" "6 2" "6 3" "6 4" "6 5" "6 6" "8 2" "8 3" "8 4" "8 5"; do set -- $a; timeout 3000 python3 b1_middle_law.py FR $1 $2 $v || echo "TIMEOUT/FAIL FR $1 $2 $v"; done; done
echo DONE
