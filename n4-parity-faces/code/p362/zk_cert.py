"""Exact F5 certificates on Z_k: LP dual rounded to rationals, verified exactly; usage tabulated by face (a, b) and by the facets used
(H pairs or non-H complements).  Usage: zk_cert.py k1 k2"""
import sys, os, json, collections
from fractions import Fraction as Fr
import numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_)
import f5lib
def nm(F, N, pairs):
    if F in pairs: return '(%d,%d)' % pairs[F][0]
    return 'n' + ''.join(str(v) for v in range(N) if F >> v & 1)
for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    N = 2 * k + 2; g = f5lib.zk(N); val, D = f5lib.phi(g, 'F5', want_dual=True)
    pairs, rels, meta, mu = D['pairs'], D['rels'], D['meta'], D['mu']
    best = None
    for den in (1, 2, 4, 6, 12, 60):
        res = collections.defaultdict(Fr)
        for F, (_, s) in pairs.items(): res[F] = Fr(s)
        cost = Fr(0); used = []
        for r, q in enumerate(rels):
            for sg, m in ((1, mu[2 * r]), (-1, mu[2 * r + 1])):
                if m > 1e-9:
                    mf = Fr(m).limit_denominator(den)
                    if mf == 0: continue
                    cost += 2 * mf; used.append((meta[r], sg, mf, q))
                    for p, F in enumerate(q): res[F] -= mf * sg * (-1) ** p
        cost += sum(abs(x) for x in res.values())
        if best is None or cost < best[0]: best = (cost, used, res, den)
        if cost <= val + 1e-9: break
    cost, used, res, den = best
    kinds = collections.Counter(('W' if b - a == 3 else 'B%d' % (b - a)) for (a, b), *_ in used)
    print(f'k {k} V {N+1} U {len(pairs)} LP {val:.3f} exact cost {cost} (k^2 = {k*k}) relations {len(used)} by type {dict(sorted(kinds.items()))} '
          f'weights {sorted(set(str(m) for *_, m, _ in used))} residual support {sum(1 for x in res.values() if x != 0)}', flush=True)
    if k <= 6:
        for (a, b), sg, mf, q in sorted(used, key=lambda x: x[0]):
            print('   ', ('W%d' % a if b - a == 3 else 'B(%d,%d)' % (a, b)), mf, ' '.join(('+' if sg * (-1) ** p > 0 else '-') + nm(F, N, pairs) for p, F in enumerate(q)))
        print('    residual:', ' '.join(f'{x}*{nm(F, N, pairs)}' for F, x in sorted(res.items(), key=lambda t: str(nm(t[0], N, pairs))) if x != 0))
