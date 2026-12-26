#!/bin/bash
# reruns the whole proof: ./run_all.sh  (about 25 minutes, 2 processes). Needs g++, python3 with pysat, cadical and drat-trim (paths at the top of cert.py).
set -e; cd "$(dirname "$0")"; export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}; mkdir -p logs
g++ -O3 -march=native -fopenmp -DHAVEFIX -std=c++17 star.cpp -o starfix 2>/dev/null
python3 weights.py 0 5/2 19/10 8/5 -10 16/5 > weights.txt 2> logs/den.txt; echo "weights $(cat weights.txt) / $(cat logs/den.txt)"
DEN=$(awk '{print $2}' logs/den.txt); C=$(cut -d' ' -f1 weights.txt); E=$((DEN/10)); D=$((20*DEN))
rm -f closed.dump open.dump
echo "== H1 (closed)"; DUMP=closed.dump ./starfix fix patterns.pat weights.txt eps $E stopbelow $E want 3 2> logs/closed.txt | tail -1 | tee -a logs/closed.txt
python3 potcheck.py closed.dump $C $E | tee logs/potcheck_closed.txt
echo "== H2' (open ends, D = 20)"; DUMP=open.dump ./starfix fix patterns.pat weights.txt eps -999999999 open $D 2> logs/open.txt | tail -1 | tee -a logs/open.txt
python3 potcheck.py open.dump $C -999999999 $D | tee logs/potcheck_open.txt
rm -f closed.dump open.dump
if [ "$1" != quick ]; then
echo "== table of one tetrahedron, proof files"; python3 certtab.py 0 1 > logs/table_drat.txt & 
echo "== patterns, proof files"; python3 cert.py patterns.pat 'range(len(PS))' > logs/patterns_drat.txt; wait
cat logs/table_drat.txt; echo "patterns verified: $(grep -c 'nopar final VERIFIED.*not verified 0' logs/patterns_drat.txt) of $(grep -c ^pattern patterns.pat)"
fi
