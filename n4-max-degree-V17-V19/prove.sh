#!/bin/bash
# usage: prove.sh V CADICAL DRAT-TRIM   (needs python-sat for the cardinality encoding)
# Builds the formula "deg >= D(V) + 1" (one-vertex count at vertex 0, 3-term GP relations through vertex 0), solves it with a
# DRAT proof and checks the proof. Expected: s UNSATISFIABLE, then s VERIFIED.
V=$1; CAD=$2; DT=$3; n=$((V-1)); m=$(( (V-1)/2 )); K=$(( m*(m-1)/2 + 1 ))
CNF=V${V}_K${K}_w_seqcounter.cnf; PR=$(mktemp /tmp/proofXXXX.drat)
PYTHONDONTWRITEBYTECODE=1 python3 "$(dirname "$0")/enc.py" $n $K w seqcounter $CNF && sha256sum $CNF
$CAD -q $CNF $PR; echo "cadical exit $? (20 = UNSAT)"
$DT $CNF $PR 2>&1 | grep -aE "s (NOT )?VERIFIED"; rm -f $PR
