while pgrep -f jobs_climb.sh >/dev/null; do sleep 5; done
M=/dev/null
TARGET=3 OBJ=sum python3 -I climb.py cheap 8 $M rand 21 40 > runs/census_sum_V8_d3.log 2>&1
TARGET=6 OBJ=sum python3 -I climb.py cheap 10 $M rand 22 90 > runs/census_sum_V10_d6.log 2>&1
for d in 2 3 4; do TARGET=$d python3 -I climb.py cheap 9 $M rand 3$d 60 > runs/census_cheap_V9_d$d.log 2>&1; done
for d in 1 2 3 4 5 6; do TARGET=$d python3 -I climb.py cheap 10 $M rand 4$d 60 > runs/census_cheap_V10_d$d.log 2>&1; done
