#!/bin/sh
# B241 batch: exact (Fraction) tests of steps 1-7 of claim T1; each run < 1 min
for T in 0 20 200; do for seed in 1 2 3; do
  timeout 100 python3 -I t1check.py grid 20 $seed S=10 nb=60 T=$T
done; done
for seed in 1 2; do timeout 100 python3 -I t1check.py lattice 30 $seed S=10 T=50; done
