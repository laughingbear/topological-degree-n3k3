"""P360: exact rational F* certificates for saved states with U > k^2 (target: cost <= k^2 - 1).
F* relations: 4-term alternating relations around faces whose complement is a window {a-1..a+4} or an end block
{0,1,2} u {b-1,b,b+1} (b >= 6) or {a-1,a,a+1} u {N-3,N-2,N-1} (a <= N-7).  Certificate: iota*1_H = sum mu s a_q + r, mu >= 0, cost = 2 sum mu + sum |r|.
Usage: certify.py N out.json states1.json [states2.json ...]"""
import sys, os, json, time, collections
from fractions import Fraction as Fr
import numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'p359'))
import famlib
from famlib import Setting, phi_fam, FAMS
N = int(sys.argv[1]); famlib.NN[0] = N; fam = FAMS['W4 + B4 end gap>=5']; S = Setting(N); k2 = S.k ** 2
states = []
for f in sys.argv[3:]:
    for d in json.load(open(f)): d['src'] = os.path.basename(f); states.append(d)
seen = set(); uniq = []
for d in states:
    k = tuple(d['facets'])
    if k not in seen: seen.add(k); uniq.append(d)
out = []; fails = []; dens = collections.Counter(); t0 = time.time(); costs = collections.Counter()
for d in uniq:
    A = S.analyse(set(d['facets'])); fl = A['facets']
    val, Q, meta, mu, _ = phi_fam(S, A, fam, want_dual=True)
    best = None
    for den in (6, 12, 24, 60):
        res = [Fr(0)] * len(fl)
        for F, s in A['iota'].items(): res[fl.index(F)] = Fr(s)
        cost = Fr(0); used = []
        for a, q in enumerate(Q):
            for sgn, m in ((1, mu[2 * a]), (-1, mu[2 * a + 1])):
                if m > 1e-9:
                    mf = Fr(m).limit_denominator(den)
                    if mf == 0: continue
                    cost += 2 * mf; used.append(dict(q=list(q), s=sgn, mu=str(mf), a=meta[a][0], b=meta[a][1]))
                    for p, t in enumerate(q): res[t] -= mf * sgn * (-1) ** p
        cost += sum(abs(x) for x in res)
        if best is None or cost < best[0]: best = (cost, used, den)
        if cost <= k2 - 1: break
    cost, used, den = best; costs[(A['U'], str(cost))] += 1
    for u in used: dens[Fr(u['mu']).denominator] += 1
    rec = dict(src=d['src'], U=A['U'], lp=val, cost=str(cost), facets=fl, relations=used, g=d.get('g'))
    out.append(rec)
    if cost > k2 - 1: fails.append((A['U'], val, str(cost)))
json.dump(out, open(sys.argv[2], 'w'))
print('states', len(uniq), 'certified cost <= k^2-1:', len(uniq) - len(fails), 'failures', fails[:8], 'denominators', dict(sorted(dens.items())),
      'max cost', max(Fr(r['cost']) for r in out), round(time.time() - t0, 1), 's')
