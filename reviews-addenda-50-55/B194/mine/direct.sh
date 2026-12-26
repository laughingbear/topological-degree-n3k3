#!/bin/bash
# B194: compile modules one by one with lean itself (no lake), into the s9 tree's .lake/build
export PATH=/home/claude/rv/B194/tools/lean-4.37.1-linux/bin:$PATH LEAN_NUM_THREADS=1
cd /home/claude/rv/B194/build/s9 || exit 1
B=.lake/build/lib/lean; LP=$PWD/$B; for p in .lake/packages/*/.lake/build/lib/lean; do LP=$LP:$PWD/$p; done; export LEAN_PATH=$LP
for m in "$@"; do f=${m//.//}; mkdir -p $B/$(dirname $f); s=$(date +%s)
  lean -M 9000 -R . -o $B/$f.olean -i $B/$f.ilean $f.lean > ../log-$m.txt 2>&1; r=$?
  echo "$m exit $r $(( $(date +%s)-s )) s, error lines $(grep -c 'error' ../log-$m.txt), sorry $(grep -c 'sorry' ../log-$m.txt)"
  [ $r = 0 ] || exit 1; done
