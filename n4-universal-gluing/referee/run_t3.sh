#!/bin/bash
cd /home/claude/ref; C=/home/claude/ug-pkg/ug-review-2026-12-04/covers
python3 -I t3_chain.py logs/t3_G3_V21.json 21 0,1,2 1/1/1 $C/g3_L-1.json $C/g3_L0.json $C/g3_L1.json > logs/t3_G3_V21.log 2>&1
python3 -I t3_chain.py logs/t3_G4_V21.json 21 0,1,2,3 3/2/1 $C/g4_L-2.json $C/g4_L-1.json $C/g4_L0.json $C/g4_L1.json $C/g4_L2.json > logs/t3_G4_V21.log 2>&1
python3 -I t3_chain.py logs/t3_G5_V21_sample.json 21 0,1,2,3,4 3/2/3 $C/g5_L-3.json $C/g5_L-2.json $C/g5_L-1.json $C/g5c_L0.json $C/g5b_L1.json $C/g5_L2.json $C/g5_L3.json sample=6 > logs/t3_G5_V21_sample.log 2>&1
python3 -I t3_chain.py logs/t3_G3_V19.json 19 0,1,2 1/1/1 $C/g3_L-1.json $C/g3_L0.json $C/g3_L1.json > logs/t3_G3_V19.log 2>&1
python3 -I t3_chain.py logs/t3_G2_V19.json 19 0,1 1/1/-1 $C/g2_L0.json > logs/t3_G2_V19.log 2>&1
echo T3DONE > logs/t3_done
