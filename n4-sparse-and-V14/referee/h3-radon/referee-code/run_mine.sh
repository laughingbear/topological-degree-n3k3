#!/bin/bash
# referee's encoder: R5 sample with Glucose 4 + checked RUP proofs, then CaDiCaL 1.9.5 without proofs
cd /home/claude/ref
PROOF=1 python3 my_results.py H 12 2 > out/myH_V12_h2_g4_proofs.txt 2>&1
PROOF=1 python3 my_results.py H 12 3 > out/myH_V12_h3_g4_proofs.txt 2>&1
PROOF=1 python3 my_results.py H 14 2 > out/myH_V14_h2_g4_proofs.txt 2>&1
PROOF=1 python3 my_results.py H 16 2 > out/myH_V16_h2_g4_proofs.txt 2>&1
PROOF=1 python3 my_results.py H 14 3 > out/myH_V14_h3_g4_proofs.txt 2>&1
PROOF=1 python3 my_results.py H 13 3 > out/myH_V13_h3_g4_proofs.txt 2>&1
PROOF=1 python3 my_results.py H 12 4 > out/myH_V12_h4_g4_proofs.txt 2>&1
PROOF=1 python3 my_results.py H 16 3 > out/myH_V16_h3_g4_proofs.txt 2>&1
echo done > out/MINE_DONE
