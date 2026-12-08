# Item 5: direct SAT of whole words in F6 with the own encoder (no transfer): lock words UNSAT, control 33 SAT.
# Also: the same at the sharpened range (j = 8, V = j + len + 1), and 233 with ALL GP relations at V = 12 (soundness direction).
import sys, time
sys.path.insert(0, '/home/claude/review/my')
from ref_f6 import *
from pysat.solvers import Cadical153

def solve_word(word, J, V, relations='F6'):
    ch = Chirotope(V); eps = moment_eps(V)
    cl, _, _ = word_instance(ch, word, J, eps, relations=relations)
    if relations == 'ALL':
        cl += gp_all_clauses(ch.chi, V)
    t0 = time.time()
    with Cadical153(bootstrap_with=cl) as so:
        r = so.solve()
    return r, len(cl), time.time() - t0

for word in ('233', '23133', '2322223', '33', '333', '32', '23', '3', '22', '323', '332'):
    J = 9; V = J + len(word) + 4
    r, n, dt = solve_word(word, J, V)
    print(f"F6  word {word:8s} J={J} V={V}: {'SAT' if r else 'UNSAT'}  ({n} clauses, {dt:.1f}s)", flush=True)
print("--- sharpened range: J = 8, V = J + len + 1")
for word in ('233', '23133', '2322223', '33'):
    J = 8; V = J + len(word) + 1
    r, n, dt = solve_word(word, J, V)
    print(f"F6  word {word:8s} J={J} V={V}: {'SAT' if r else 'UNSAT'}  ({dt:.1f}s)", flush=True)
print("--- mirror words (reversals), J = 9")
for word in ('332', '33132', '3222232'):
    J = 9; V = J + len(word) + 4
    r, n, dt = solve_word(word, J, V)
    print(f"F6  word {word:8s} J={J} V={V}: {'SAT' if r else 'UNSAT'}  ({dt:.1f}s)", flush=True)
print("--- all 3-term GP relations on C(V,4) (superset of F6's clauses): 233 and 33 at V = 12, J = 8")
for word in ('233', '33'):
    r, n, dt = solve_word(word, 8, 12, relations='ALL')
    print(f"ALL word {word:8s} J=8 V=12: {'SAT' if r else 'UNSAT'}  ({n} clauses, {dt:.1f}s)", flush=True)
