#!/bin/bash
# Re-check the window certificates of Addendum 37: for each CNF (UNSAT at L(k)+1), run CaDiCaL with DRAT output and drat-trim.
# usage: CADICAL=/path/to/cadical DRATTRIM=/path/to/drat-trim ./verify.sh [encR|encL]
# Tested with CaDiCaL 2.1.3 (commit f13d744) and drat-trim commit 2e3b2dc.
set -u; ENC=${1:-encR}; CAD=${CADICAL:-cadical}; DT=${DRATTRIM:-drat-trim}; T=$(mktemp -d)
cd "$(dirname "$0")/$ENC"
for f in *.cnf.gz; do
  zcat "$f" > $T/x.cnf
  r=$($CAD -q $T/x.cnf $T/x.drat | head -1)
  d=$($DT $T/x.cnf $T/x.drat -t 20000 2>&1 | grep -a -o 's VERIFIED\|s NOT VERIFIED')
  echo "$f: $r | drat-trim: $d"; rm -f $T/x.drat
done
rm -rf $T
