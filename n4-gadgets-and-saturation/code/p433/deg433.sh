#!/bin/bash
# deg433.sh N [cap]: (DEG1) for every i up to mirror image and (DEG2), exact, class mode without symmetry. Output: logs/deg_N{N}_*.json
N=$1; n=$((N-1)); CAP=${2:-1200}
cd /home/claude/results/p433
for i in $(seq 1 $(( n / 2 ))); do
  python fb433.py --N $N --arcs $i,$((i+1)) --arcmin $((n-1)) --nogadget --mode class --cap $CAP --out logs/deg_N${N}_i$i | tail -1 | python -c "
import sys, json; d = json.loads(sys.stdin.read()); print(json.dumps(dict(N=d['args']['N'], arcs=d['args']['arcs'], arcmin=d['args']['arcmin'], complete=d['complete'], models=d['counts']['models'], free=d['free_count'], undecided=d['counts']['undecided'], first=d['free_first'][:2], sec=d['sec'])))"
done
python fb433.py --N $N --arcs 1,$n --arcmin $n --nogadget --mode class --cap $CAP --out logs/deg_N${N}_ends | tail -1 | python -c "
import sys, json; d = json.loads(sys.stdin.read()); print(json.dumps(dict(N=d['args']['N'], arcs=d['args']['arcs'], arcmin=d['args']['arcmin'], complete=d['complete'], models=d['counts']['models'], free=d['free_count'], undecided=d['counts']['undecided'], first=d['free_first'][:2], sec=d['sec'])))"
