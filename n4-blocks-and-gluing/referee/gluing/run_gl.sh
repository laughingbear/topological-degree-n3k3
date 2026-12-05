#!/bin/bash
# run_gl.sh OUT TIMEOUT spec... : one process per spec so a slow one cannot block the rest
B=/home/claude/bundle/gluing-review-2026-12-04; out=$1; to=$2; shift 2
for s in "$@"; do timeout $to python3 t1_gl.py $B $out "$s" || echo "TIMEOUT_OR_FAIL $s"; done
