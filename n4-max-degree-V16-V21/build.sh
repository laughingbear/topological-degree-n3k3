#!/bin/bash
# usage: build.sh V        (V = 16 or 21; needs python-sat)
# Rebuilds the base formula G(V) with the thirty-ninth addendum's encoder and the 16 cubes, and prints the sha256 of each
# (compare with cnf.SHA256SUMS). To re-check one cube:  CADICAL -q cube_xxxx.cnf p.drat ; DRAT-TRIM cube_xxxx.cnf p.drat
V=$1; n=$((V-1)); m=$(( (V-1)/2 )); K=$(( m*(m-1)/2 + 1 )); H="$(cd "$(dirname "$0")" && pwd)"
case $V in 16) VARS=295,340,240,376;; 21) VARS=781,859,690,925;; *) echo "V must be 16 or 21"; exit 1;; esac
B=V${V}_K${K}_w_seqcounter.cnf
PYTHONDONTWRITEBYTECODE=1 python3 "$H/../n4-max-degree-V17-V19/enc.py" $n $K w seqcounter $B && sha256sum $B
mkdir -p cubes_V$V && python3 "$H/mkcubes.py" $B $VARS cubes_V$V && sha256sum cubes_V$V/*.cnf
