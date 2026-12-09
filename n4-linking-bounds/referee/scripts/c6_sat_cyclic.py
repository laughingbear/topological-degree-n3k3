
# c6_sat_cyclic.py -- extra check: CLOSED m-gon of columns, hexagon base 0..5, all 3-term GP relations on all 6+m points, exact signed
# sinks in rows 1..4.  max of the cyclic gain sum = an oriented-matroid upper bound for lk(hexagon, m-gon) (real configurations are a subset).
import sys, time
sys.path.insert(0, 'scripts'); from c6_sat import Enc
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def cyc_max(m, nbase=6):
    E = Enc(); cols = [10 + t for t in range(m)]; E.gp(list(range(nbase)) + cols); pos = []; neg = []
    for t in range(m):
        a, b = cols[t], cols[(t + 1) % m]
        for i in range(1, nbase - 1):
            p, n = E.sink((i, i + 1, a, b)); pos.append(p); neg.append(n)     # lit() handles the sign of the unsorted last column pair
    lits = pos + [-n for n in neg]
    def ok(W):
        enc = CardEnc.atleast(lits, bound=W + len(neg), top_id=E.nv, encoding=EncType.totalizer)
        with Cadical153(bootstrap_with=E.cl + enc.clauses) as so: return so.solve()
    W = 0
    while ok(W + 1): W += 1
    return W
if __name__ == '__main__':
    nbase = int(sys.argv[1]); t0 = time.time()
    for m in range(3, int(sys.argv[2]) + 1):
        W = cyc_max(m, nbase); print(f'base {nbase}-gon, closed {m}-gon: max cyclic gain (GP sign maps) = {W};  floor(n/2)*m/2 = {(nbase // 2) * m / 2};  [{time.time() - t0:.0f}s]', flush=True)
