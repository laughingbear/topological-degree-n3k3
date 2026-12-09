#!/bin/bash
# usage: run_drat.sh DIR LOG ; drat-trim on every w*.cnf / w*.drat pair in DIR; logs status line + exit code
D=$1; LOG=$2; : > $LOG
for c in $D/w*.cnf; do b=${c%.cnf}; w=$(basename $b)
  timeout 3000 /home/claude/drat-trim/drat-trim $c $b.drat > /tmp/dt_$w.out 2>&1; rc=$?
  r=$(tr '\r' '\n' < /tmp/dt_$w.out | grep -E '^s ' | tail -1)
  t=$(grep -o 'verification time: [0-9.]*' /tmp/dt_$w.out)
  echo "$w | $r | exit=$rc | $t" >> $LOG; done
echo DONE >> $LOG
