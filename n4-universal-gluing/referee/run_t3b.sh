#!/bin/bash
cd /home/claude/ref; C=/home/claude/ug-pkg/ug-review-2026-12-04/covers
python3 -I t3_chain.py logs/t3_G5_V21_all.json 21 0,1,2,3,4 3/2/3 $C/g5_L-3.json $C/g5_L-2.json $C/g5_L-1.json $C/g5c_L0.json $C/g5b_L1.json $C/g5_L2.json $C/g5_L3.json > logs/t3_G5_V21_all.log 2>&1
python3 -I t3_chain.py logs/t3_G4_V19.json 19 0,1,2,3 3/2/1 $C/g4_L-2.json $C/g4_L-1.json $C/g4_L0.json $C/g4_L1.json $C/g4_L2.json > logs/t3_G4_V19.log 2>&1
python3 -I t3_chain.py logs/t3_G5_V19_all.json 19 0,1,2,3,4 3/2/3 $C/g5_L-3.json $C/g5_L-2.json $C/g5_L-1.json $C/g5c_L0.json $C/g5b_L1.json $C/g5_L2.json $C/g5_L3.json > logs/t3_G5_V19_all.log 2>&1
echo T3BDONE > logs/t3b_done
