#!/bin/bash
# usage: bash run_final.sh FINAL.pat weights.json [D]     (D in units; default 2*c0)
set -e; cd "$(dirname "$0")"
python3 typetable.py | tail -1
g++ -O2 -std=c++20 -o dp dp.cpp
python3 dp.py "$1" "$2" ${3:+--D $3} | tee dp-final.txt
python3 check_patterns.py "$1" | tee cp-final.txt | grep -v PROVED
