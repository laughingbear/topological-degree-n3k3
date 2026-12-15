#!/bin/bash
# P462 DRAT pipeline. usage: p462.sh <slot> <mask>...   (Instabox, /data/p461)
cd /data/p461; mkdir -p p462/work p462/logs
CNF=cnf/N16q_base.cnf; VARS=(27 39 118 130 573 585); SLOT=$1; shift
for m in "$@"; do
  [ -e p462/logs/cube$m.done ] && continue
  mkdir p462/work/claim$m 2>/dev/null || continue
  W=p462/work/c$m.cnf; P=p462/work/c$m.drat; L=p462/logs/cube$m.log
  read -r _ _ nv nc < <(head -1 $CNF)
  { echo "p cnf $nv $((nc+6))"; tail -n +2 $CNF; for i in 0 1 2 3 4 5; do v=${VARS[$i]}; if (( (m>>i)&1 )); then echo "-$v 0"; else echo "$v 0"; fi; done; } > $W
  echo "slot$SLOT cube $m start $(date -u +%FT%TZ) cnf_sha $(sha256sum $W | cut -c1-16)" >> $L
  /usr/bin/time -f "cadical wall %e s maxrss %M KB" /data/cadical/build/cadical -q $W $P >> $L 2>&1; rc=$?
  echo "cadical exit $rc (20 = UNSAT) proof_bytes $(stat -c %s $P) $(date -u +%FT%TZ)" >> $L
  if [ $rc -eq 20 ]; then
    /usr/bin/time -f "drat-trim wall %e s maxrss %M KB" /data/drat-trim/drat-trim $W $P -t 100000 > p462/logs/cube$m.dt 2>&1
    tr "\r" "\n" < p462/logs/cube$m.dt | grep -E "^s |c verification time" >> $L; tail -1 p462/logs/cube$m.dt >> $L
    if tr "\r" "\n" < p462/logs/cube$m.dt | grep -q "^s VERIFIED"; then echo "VERIFIED $(date -u +%FT%TZ)" >> $L; touch p462/logs/cube$m.done; fi
  fi
  rm -f $P $W   # proof and cube CNF are temporary; log keeps sizes and verdict
done
