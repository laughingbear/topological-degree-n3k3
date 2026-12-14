#!/bin/bash
# P443 on the Instabox: P442 leftover exhaustive runs (code unchanged). Rerunning restarts queries from scratch (no resume inside a SAT call).
cd /data/p443; export P442_PK=/data/p443/p442-package PYTHONPATH=.; mkdir -p out logs
nohup python3 cmaxsat.py 14 86400 out/cmaxsat_N14_QL_a12.jsonl only=QL amin=12 amax=12 > logs/cmaxsat_N14_QL_a12.log 2>&1 &
nohup python3 cmaxsat.py 14 86400 out/cmaxsat_N14_QL_a13.jsonl only=QL amin=13 amax=13 > logs/cmaxsat_N14_QL_a13.log 2>&1 &
nohup python3 cmaxsat.py 14 86400 out/cmaxsat_N14_QL_a14p.jsonl only=QL amin=14 amax=21 > logs/cmaxsat_N14_QL_a14p.log 2>&1 &
nohup python3 cmaxsat.py 15 86400 out/cmaxsat_N15_QB.jsonl only=QB > logs/cmaxsat_N15_QB.log 2>&1 &
