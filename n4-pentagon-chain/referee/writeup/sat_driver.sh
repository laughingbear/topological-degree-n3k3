#!/bin/bash
# Referee driver: shipped p320_cyclic_sat.py re-runs
cd /home/claude/pkg/n4-pentagon-chain/code
LOG=/home/claude/runs/p320_reruns.out
: > $LOG
run(){ python3 p320_cyclic_sat.py "$@" >> $LOG 2>&1; }
# octagon windows k=1..5: SAT at L3(k), UNSAT at L3(k)+1, UNSAT at 2k+3
run 8 1 3 win; run 8 1 4 win; run 8 1 5 win
run 8 2 6 win; run 8 2 7 win
run 8 3 7 win; run 8 3 8 win; run 8 3 9 win
run 8 4 10 win; run 8 4 11 win
run 8 5 11 win; run 8 5 12 win; run 8 5 13 win
# pentagon closed m-gons m=3..9: SAT at max, UNSAT at max+1
run 5 3 2 cyc; run 5 3 3 cyc
run 5 4 4 cyc; run 5 4 5 cyc
run 5 5 4 cyc; run 5 5 5 cyc
run 5 6 6 cyc; run 5 6 7 cyc
run 5 7 6 cyc; run 5 7 7 cyc
run 5 8 8 cyc; run 5 8 9 cyc
run 5 9 9 cyc; run 5 9 10 cyc
echo "DRIVER DONE" >> $LOG
