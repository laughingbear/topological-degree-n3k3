#!/bin/bash
# D2 attack + controls (distance 1, every map)
for V in 5 6 7 8 9 10 11 12 13 14; do b=$(( (V-3)/2 )); st=$(( V>=10 ? 200000 : 80000 ))
  ./search $V 1 A 1 $((2*b-1)) 12 21 out/hits_Actl_d1.txt $st         # control: S=2b-1 at distance 1
  ./search $V 1 A 1 $((2*b)) 45 22 out/hits_A_d1.txt $st              # ATTACK: S=+2b
  ./search $V 1 A -1 $((2*b)) 30 23 out/hits_A_d1.txt $st             # ATTACK: S=-2b
done
# R^3 control: deg = 2b-1 at distance 2 with points
for V in 6 8 10 12 14; do b=$(( (V-4)/2 )); ./search $V 2 P 1 $((2*b-1)) 20 31 out/hits_Pctl_d2.txt 300000; done
