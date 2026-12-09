#!/bin/bash
# (c) Referee's mutation tests on the shipped encoding-B CNF/DRAT pairs. Every mutant must be REJECTED by drat-trim.
#  M1  proof of an UNSAT word applied to the encoding-B CNF of a SAT word (control, satisfiable => no refutation can exist)
#  M2  one clause of the drat-trim core deleted from the CNF
#  M3  proof truncated to its first half (no empty clause derived)
#  M4  one literal flipped in one core lemma near the end of the proof
#  M5  proof of word X applied to the CNF of a different UNSAT word Y (not a mutation that must fail; reported for information)
DT=/home/claude/drat-trim/drat-trim; W=/home/claude/check/w21; T=/tmp/mut; mkdir -p $T; cd $T
st() { $DT "$@" 2>&1 | tr '\r' '\n' | grep -E '^s ' | tail -1; }
echo "== M1: UNSAT proofs on CNFs of SAT control words (built by the package's own p308_indep.build)"
cd /home/claude/run && P308_OUT=$T/sat python3 p308_indep.py 1313133 1322223 2213133 >/dev/null 2>&1; cd $T
for pair in "2313133 1313133" "2322223 1322223" "3213133 2213133"; do set -- $pair
  echo "M1 proof w$1 on SAT cnf w$2: $(st sat/w$2.cnf $W/w$1.drat)"; done
for w in 2313133 3313133 3222223; do
  $DT $W/w$w.cnf $W/w$w.drat -c core_$w.cnf > /dev/null 2>&1
  # M2: delete a core clause (the 5th core clause, a relation or state clause) from the CNF
  python3 -I - "$W/w$w.cnf" "core_$w.cnf" "m2_$w.cnf" <<'EOF'
import sys
cnf, core, out = sys.argv[1:4]
L = open(cnf).read().split('\n'); hdr = L[0].split(); cl = [l for l in L[1:] if l.strip()]
cc = [l for l in open(core).read().split('\n')[1:] if l.strip()]
norm = lambda s: tuple(sorted(int(x) for x in s.split()[:-1]))
target = norm(cc[len(cc)//2]); keep = [l for l in cl if norm(l) != target]
assert len(keep) == len(cl) - 1, (len(keep), len(cl))
open(out, 'w').write(f"p cnf {hdr[2]} {len(keep)}\n" + '\n'.join(keep) + '\n'); print("   deleted core clause", target)
EOF
  echo "M2 w$w (core clause deleted): $(st m2_$w.cnf $W/w$w.drat)"
  n=$(wc -l < $W/w$w.drat); head -n $((n/2)) $W/w$w.drat | grep -v '^0$' > m3_$w.drat
  echo "M3 w$w (proof truncated to $((n/2)) of $n lines): $(st $W/w$w.cnf m3_$w.drat)"
  # M4: flip the first literal of the last non-deletion lemma before the empty clause
  python3 -I - "$W/w$w.drat" "m4_$w.drat" <<'EOF'
import sys
L = open(sys.argv[1]).read().split('\n'); idx = [i for i, l in enumerate(L) if l.strip() and not l.startswith('d') and l.strip() != '0']
i = idx[-1]; t = L[i].split(); t[0] = str(-int(t[0])); L[i] = ' '.join(t); open(sys.argv[2], 'w').write('\n'.join(L)); print("   flipped lemma line", i + 1)
EOF
  echo "M4 w$w (one lemma literal flipped): $(st $W/w$w.cnf m4_$w.drat)"
done
echo "== M5 (information only): proof of 2313133 on CNF of 2313223: $(st $W/w2313223.cnf $W/w2313133.drat)"
echo "== unmutated control: $(st $W/w2313133.cnf $W/w2313133.drat)"
