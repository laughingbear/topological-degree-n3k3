#!/bin/bash
# Rerun of the package's own verifyB.py with NOR=1 (family G), exactly the README commands. Outputs to /home/claude/ref/rerun/
cd /home/claude/ug-pkg/ug-review-2026-12-04/code
O=/home/claude/ref/rerun
( time NOR=1 U3=0,1       SLOPE=1/1/-1 python3 -I verifyB.py $O/rerun_G2.json ../covers/g2_L0.json ) > $O/rerun_G2.log 2>&1
( time NOR=1 U3=0,1,2     SLOPE=1/1/1  python3 -I verifyB.py $O/rerun_G3.json ../covers/g3_L-1.json ../covers/g3_L0.json ../covers/g3_L1.json ) > $O/rerun_G3.log 2>&1
( time NOR=1 U3=0,1,2,3   SLOPE=3/2/1  python3 -I verifyB.py $O/rerun_G4.json ../covers/g4_L-2.json ../covers/g4_L-1.json ../covers/g4_L0.json ../covers/g4_L1.json ../covers/g4_L2.json ) > $O/rerun_G4.log 2>&1
( time NOR=1 U3=0,1,2,3,4 SLOPE=3/2/3  python3 -I verifyB.py $O/rerun_G5.json ../covers/g5_L-3.json ../covers/g5_L-2.json ../covers/g5_L-1.json ../covers/g5c_L0.json ../covers/g5b_L1.json ../covers/g5_L2.json ../covers/g5_L3.json ) > $O/rerun_G5.log 2>&1
echo ALLDONE >> $O/rerun_G5.log
