#!/bin/bash
# stronger R^3 attack on D1 (mode Q), with controls
for V in 6 8 10 12 14; do b=$(( (V-4)/2 ))
  ./search4 $V 2 Q 1 $((2*b-1)) 15 71 out/hits_Qctl_d2.txt 300000     # control: deg = 2b-1 with points
  ./search4 $V 2 Q 1 $((2*b)) 60 72 out/hits_Q_d2.txt 300000         # ATTACK: deg = +2b
  ./search4 $V 2 Q -1 $((2*b)) 45 73 out/hits_Q_d2.txt 300000        # ATTACK: deg = -2b
done
