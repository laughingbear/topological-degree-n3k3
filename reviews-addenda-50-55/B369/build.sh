#!/bin/bash
# own rebuild of MThree into this folder only
export PATH=/opt/lean/lean-4.37.1-linux/bin:$PATH
B=/home/claude/lean707/B369; O=$B/olean; mkdir -p $O/MThree
export LEAN_PATH=$O:$(cat /tmp/lp)
cd $B
for f in Plane Arcs Cor7Gen Cor7 Halve Near Scale Whole Quoted Grids Heights M3; do
 s=$(date +%s)
 lean lean/$f.lean -o $O/MThree/$f.olean -i $O/MThree/$f.ilean > $O/$f.log 2>&1; r=$?
 echo "$f rc=$r $(( $(date +%s)-s ))s"; grep -A3 "error\|sorry\|depends on axioms" $O/$f.log
 [ $r = 0 ] || exit 1
done
