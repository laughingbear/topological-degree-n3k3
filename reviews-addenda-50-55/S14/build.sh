#!/bin/bash
# ./build.sh Module.Name ... : compile in the given order from S14/lean/route-1 into S14/out
. "$(dirname "$0")/env.sh"; cd $S14/lean/route-1
for m in "$@"; do f=${m//.//}; mkdir -p $S14/out/$(dirname $f); s=$(date +%s)
 lean -M 9000 -R . -o $S14/out/$f.olean -i $S14/out/$f.ilean $f.lean > $S14/log/$m.log 2>&1; r=$?
 echo "$m exit $r $(( $(date +%s)-s )) s, errors $(grep -c 'error' $S14/log/$m.log), sorry $(grep -c 'sorry' $S14/log/$m.log)"
 [ $r = 0 ] || exit 1; done
