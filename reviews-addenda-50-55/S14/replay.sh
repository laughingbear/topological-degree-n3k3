#!/bin/bash
# replay every compiled module with the kernel (leanchecker), one after the other
. "$(dirname "$0")/env.sh"; cd $S14/lean/route-1
for m in "$@"; do s=$(date +%s); leanchecker $m > $S14/log/replay-$m.log 2>&1; echo "$m replay exit $? $(( $(date +%s)-s )) s"; done
