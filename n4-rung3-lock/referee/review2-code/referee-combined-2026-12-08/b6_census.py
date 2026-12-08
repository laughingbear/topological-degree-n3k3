# Referee B6: the "tight words" census of the rung-pattern record at rung 3 (all GP): words of length 4 and 5 over letters -3..3
# whose sum equals L_3(len) and all of whose windows obey L_3.  Record: 33 such words, 31 tested, 29 allowed, 2 forbidden (23033 / 33032).
# Here: all of them are tested, own encoder, all GP on V = 8 + len + 1 points (first column 8).  A negative letter g means "gain >= g".
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import Enc, sys_allgp, word_sat, Lj
def legal(w): return all(sum(w[a:b]) <= Lj(3, b - a) for a in range(len(w)) for b in range(a + 1, len(w) + 1))
for lo in (0, -3):
    words = [w for n in (4, 5) for w in itertools.product(range(lo, 4), repeat=n) if sum(w) == Lj(3, n) and legal(w)]
    print(f"letters {lo}..3: {len(words)} words at the law with every window legal ({sum(len(w) == 4 for w in words)} of length 4, {sum(len(w) == 5 for w in words)} of length 5)")
res = {}
for w in words:
    e = Enc(); sys_allgp(e, 8 + len(w) + 1); res[w] = word_sat(e, 6, 8, list(w))
forb = [''.join(map(str, w)) if min(w) >= 0 else str(w) for w, r in res.items() if not r]
print(f"tested {len(res)}: allowed {sum(res.values())}, forbidden {len(forb)}: {forb}")
