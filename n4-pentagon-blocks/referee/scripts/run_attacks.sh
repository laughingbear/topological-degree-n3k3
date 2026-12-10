#!/bin/bash
cd /home/claude/review
for V in 9 10 11 12 13 14 15; do python3 attack_real.py b1 $V 7 | tail -1; done
for V in 8 9 10 11 12 13 14; do python3 attack_real.py block $V 7 | tail -1; done
for k in 2 3 4 5 6; do python3 attack_real.py hept $k 7 | tail -1; done
echo ATTACKDONE
