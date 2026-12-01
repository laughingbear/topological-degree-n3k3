#!/bin/bash
# D1 attack + controls (distance 2, even V)
for V in 6 8 10 12 14; do b=$(( (V-4)/2 )); st=$(( V>=10 ? 200000 : 80000 ))
  ./search $V 2 A 1 $((2*b)) 25 11 out/hits_A_d2.txt $st            # control: S=2b without half-space
  ./search $V 2 B 1 $((2*b-1)) 25 12 out/hits_Bctl_d2.txt $st        # control: half-space and S=2b-1
  ./search $V 2 B 1 $((2*b)) 70 13 out/hits_B_d2.txt $st             # ATTACK: half-space and S=+2b
  ./search $V 2 B -1 $((2*b)) 70 14 out/hits_B_d2.txt $st            # ATTACK: half-space and S=-2b
  ./search $V 2 P 1 $((2*b)) 50 15 out/hits_P_d2.txt 300000          # ATTACK in R^3: deg=+2b
  ./search $V 2 P -1 $((2*b)) 50 16 out/hits_P_d2.txt 300000         # ATTACK in R^3: deg=-2b
done
