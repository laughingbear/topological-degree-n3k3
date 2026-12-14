#!/bin/sh
# (V2) hunt, item 4: two parallel chains, 30 min each (60 CPU-min in total).  usage: sh run_hunts.sh RUN_DIR LOG_DIR
R=$1; L=$2; C=$(dirname "$0")
( python3 $C/item4_v2.py hunt $R $L/hunt_N8_random.log 8 801 600 random
  python3 $C/item4_v2.py hunt $R $L/hunt_N8_thmC.log 8 802 300 thmC
  python3 $C/item4_v2.py hunt $R $L/hunt_N9_random.log 9 901 600 random
  python3 $C/item4_v2.py hunt $R $L/hunt_N9_witness.log 9 902 300 witness ) > /dev/null 2>&1 &
( python3 $C/item4_v2.py hunt $R $L/hunt_N10_samples.log 10 1001 900 samples
  python3 $C/item4_v2.py hunt $R $L/hunt_N10_random.log 10 1002 600 random
  python3 $C/item4_v2.py hunt $R $L/hunt_N10_witness.log 10 1003 300 witness ) > /dev/null 2>&1 &
wait
