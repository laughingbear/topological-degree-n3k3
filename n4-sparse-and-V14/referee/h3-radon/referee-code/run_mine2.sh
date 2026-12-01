#!/bin/bash
cd /home/claude/ref
PROOF=1 python3 my_results.py H 13 4 > out/myH_V13_h4_g4_proofs.txt 2>&1
PROOF=1 python3 my_results.py H 13 5 lean > out/myH_V13_h5_lean_g4_proofs.txt 2>&1
PROOF=1 python3 my_results.py H 14 4 > out/myH_V14_h4_g4_proofs.txt 2>&1
PROOF=1 python3 my_results.py H 14 5 lean > out/myH_V14_h5_lean_g4_proofs.txt 2>&1
echo done > out/MINE2_DONE
