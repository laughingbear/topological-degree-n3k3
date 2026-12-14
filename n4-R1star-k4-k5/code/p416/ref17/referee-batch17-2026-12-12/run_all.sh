#!/bin/sh
# Batch-17 referee: reruns every own check.  usage: sh run_all.sh PATH/TO/batch17-review-2026-12-12/run [quick]
#   (the package's run/ folder made by its setup.sh; only input data are read from it, no package code is imported)
# needs python3 with numpy + scipy >= 1.9, and gcc.  'quick' skips the long searches (hunts and chirotope walks).
set -e
R=$(cd "$1" && pwd); H=$(cd "$(dirname "$0")" && pwd); C=$H/code; L=$H/logs_rerun; mkdir -p $L
gcc -O3 -o $C/phiH $C/phiH.c
python3 $C/test_core17.py $L/test_core17.log
python3 $C/item1_phiH.py $R $L/item1_phiH
python3 $C/item1c_orders.py $L/item1c_orders.log > /dev/null
python3 $C/item1d_eq.py $R $L/item1d_eq.log
python3 $C/item2_ldel.py $R $L/item2_ldel.log
python3 $C/item3_v1.py $R $L/item3_v1.log
python3 $C/item4_v2.py sample $R $L/item4_sample.log
python3 $C/item4_exhaustive6.py $L/item4_exhaustive6.log
python3 $C/item5_om.py $R $L/item5_abc.log abc
python3 $C/item5_om.py $R $L/item5_d.log d
python3 $C/item5_omk5.py $R $L/item5_omk5.log
python3 $C/item6_alt.py $L/item6_alt.log
if [ "$2" != "quick" ]; then
  sh $C/run_hunts.sh $R $L
  python3 $C/item9_chiro.py $R $L/item9_k3.log 3 900 93 &
  python3 $C/item9_chiro.py $R $L/item9_k4.log 4 1500 94 &
  wait
fi
echo "done; logs in $L (compare with logs/)"
