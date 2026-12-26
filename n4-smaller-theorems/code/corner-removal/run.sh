# run.sh m core hom [limit]
f=/tmp/q_$1_$2_$3.cnf; i=$(./gen $1 $2 $3 $f); r=$(cadical/build/cadical -t ${4:-120} $f | grep "^s" ); echo "m $1 core $2 hom $3: $i : ${r:-TIME}"; rm -f $f
