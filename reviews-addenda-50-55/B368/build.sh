#!/bin/bash
export PATH=/opt/lean/lean-4.37.1-linux/bin:$PATH
R=/home/claude/lean707/B368
# project's own oleans are taken OUT of the path; mine come first
export LEAN_PATH=$R/build:$(tr ':' '\n' < /tmp/lp | grep -v '/proj/.lake/build/lib/lean$' | paste -sd:)
cd $R/src
for f in Curve/Statement Curve/Walls Curve/Arc Curve/Runs Curve/Count Curve/Final JThm/Statement JThm/Curves JThm/Count3 JThm/Count4 JThm/Geo JThm/Reduce JThm/Rate JThm/Final; do
 s=$(date +%s); lean $f.lean -o $R/build/$f.olean -i $R/build/$f.ilean > $R/build/$(echo $f|tr / _).log 2>&1; r=$?
 echo "$f exit=$r $(( $(date +%s)-s ))s"; [ $r = 0 ] || exit 1
done; echo ALLDONE
