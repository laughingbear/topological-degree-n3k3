#!/bin/bash
# P506 V=16: 16 cubes, 4 workers; per cube: cadical with DRAT proof, then drat-trim, log one line, delete the proof.
D=/data/v16; C=$1; DT=$2; cd $D
run() { f=$1; b=$(basename $f .cnf); [ -f res/$b.res ] && return
  s=$(date +%s); nice -n 10 $C -q $f proofs/$b.drat > res/$b.cad 2>&1; rc=$?; m=$(date +%s)
  if [ $rc -eq 20 ]; then v=$(nice -n 10 $DT $f proofs/$b.drat 2>&1 | grep -aoE "s (NOT )?VERIFIED" | tail -1); else v="no-drat rc=$rc"; fi
  e=$(date +%s); sz=$(stat -c %s proofs/$b.drat 2>/dev/null); rm -f proofs/$b.drat
  echo "$(date -u +%FT%TZ) $b sha=$(sha256sum $f | cut -c1-16) rc=$rc solve=$((m-s))s proof=${sz}B drat='$v' check=$((e-m))s" | tee res/$b.res >> results.log; }
export -f run; export C DT D
mkdir -p res proofs; ls cubes/*.cnf | xargs -P 4 -I{} bash -c 'run {}'
echo "$(date -u +%FT%TZ) ALL DONE" >> results.log
