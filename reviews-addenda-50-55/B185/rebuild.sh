#!/bin/bash
# Rebuild every file from source with plain lean (no lake), writing only inside this folder's build/.
# Mathlib is read from route-1's packages, nothing is written there.
B=/home/claude/round-14/B185; P=/home/claude/round-14/route-1/.lake/packages
LP=$B/build; for d in $P/*/.lake/build/lib/lean; do LP=$LP:$d; done
export LEAN_PATH=$LP; export PATH=/opt/lean/lean-4.37.1-linux/bin:$PATH
cd $B/lean
L=(TwoPolygons/{Signs,Finite,Finite2,Zig,ThmZ,Perturb,ZClosed,Main,Final} LeanShapes/{Defs,Transport,Lemma1,Blocks,Reduction,Sanity,Complex,Beta,Moves,Flags,Rect,Grid,Grid2,Grid3,Geom,Link,Final,Lower} LeanShapes)
[ $# -gt 0 ] && L=("$@")
for f in "${L[@]}"; do
  s=$(date +%s)
  lean -o $B/build/$f.olean -i $B/build/$f.ilean $f.lean > $B/build/$f.log 2>&1; r=$?
  echo "$f exit=$r $(( $(date +%s)-s ))s errors=$(grep -c 'error' $B/build/$f.log) sorry=$(grep -c sorry $B/build/$f.log)"
  [ $r -ne 0 ] && { head -20 $B/build/$f.log; exit 1; }
done
echo DONE
