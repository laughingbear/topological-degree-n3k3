#!/bin/sh
# usage: drat_one.sh kind V a b   -> solves with Glucose 4 writing a DRUP proof, checks it with drat-trim, prints one line
n=$(echo "$@" | tr ' ' '_'); d=$(dirname "$0")/drat
r=$(CNF=$d/$n.cnf PROOF=$d/$n.drup python3 -I $(dirname "$0")/q.py "$@")
v=$(timeout 3000 ${DRAT_TRIM:-drat-trim} $d/$n.cnf $d/$n.drup -t 3000 2>&1 | grep -a -o -E "s (NOT )?VERIFIED|s DERIVATION|s ERROR.*|TIMEOUT.*" | head -1)
sz=$(du -h $d/$n.drup | cut -f1)
echo "$r | proof $sz | drat-trim: $v"
rm -f $d/$n.cnf $d/$n.drup
