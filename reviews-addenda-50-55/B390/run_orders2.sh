#!/bin/bash
cd /home/claude/blitz-D-2026-12-26/readers/B390
while pgrep -f "orders.py 1250" > /dev/null; do sleep 2; done
nice -10 timeout 520 python3 orders2.py 430 0 > orders2_0.out 2>&1 &
nice -10 timeout 520 python3 orders2.py 430 1 > orders2_1.out 2>&1 &
wait
