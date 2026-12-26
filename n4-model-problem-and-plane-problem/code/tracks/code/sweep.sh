#!/bin/bash
# all 12 classes of hub orders of the 3 x 4 track; $1 = seconds, $2 = seed
for s in 0123 0132 0213 0231 0312 0321 1023 1032 1203 1302 2013 2103; do echo "$s seed $2: $(SHF=$s MO=1 nice -n 10 ./trs 3 4 $1 $2 ../out/s34_${s}_$2.txt | tail -1)"; done
