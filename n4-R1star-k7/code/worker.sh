#!/bin/bash
# P461 resumable cube worker.  usage: worker.sh <PY> <tag> <slot> <mask list...>
# Claims a mask with mkdir (atomic); skips masks with done/<m> or skip/<m> (skip = finished on the other machine).
# Per-cube timeout 6 h; exit status recorded in logs/<tag>.status.
PY=$1; TAG=$2; SLOT=$3; shift 3
cd "$(dirname "$0")"; mkdir -p claims done skip logs
for m in "$@"; do
  [ -e done/$m ] || [ -e skip/$m ] && continue
  mkdir claims/$m 2>/dev/null || continue
  echo "$(date -u +%FT%TZ) slot$SLOT start $m" >> logs/$TAG.status
  timeout 21600 $PY p461.py cube $TAG $m >> logs/$TAG.slot$SLOT.out 2>&1
  rc=$?
  echo "$(date -u +%FT%TZ) slot$SLOT end $m rc=$rc" >> logs/$TAG.status
  if [ $rc -eq 0 ]; then touch done/$m; else rmdir claims/$m; echo $m >> logs/$TAG.failed; fi
done
echo "$(date -u +%FT%TZ) slot$SLOT finished list" >> logs/$TAG.status
