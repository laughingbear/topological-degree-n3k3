run() { python3 anneal.py "$@"; }
( for c in "4 8" "5 9" "6 6" "5 5" "3 7" "9 9"; do run R3 $c 400000 11 2; done ) > ann_R3.log 2>&1 &
( for c in "6 7" "7 7" "8 8"; do run R3 $c 400000 12 2; done; for c in "9 9" "6 6" "5 9"; do run S3 $c 300000 13 2; done ) > ann_mix.log 2>&1 &
wait
