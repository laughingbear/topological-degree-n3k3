"""P365: exact parity-face certificates at V = 11 for the hardest stored walk states (U > k^2 = 16), as worked examples for the hand step.
For each state: the parity LP (lib364.solve(g, 'par')) dual is rounded to rationals and verified exactly; the certificate is written in the
format of p360/check_cert.py and of the batch-6 referee's check_certs.py (facets = the full Gale complex; at N = 10 every parity face is a
window or an end block, so both checkers' F* mode applies), with iota fixed to the sphere orientation (global sign matched).
Also writes a readable rendering in tile language (P364 Lemma G): tiles C(s,t), singletons S(s); faces W(s) = T(2s-1,2s+2), B(s,t) = T(2s-1,2t);
shared facets X(s,t) (complement {2s} u D_2t) and Y(s,t) (complement D_{2s-1} u {2t+1}); other non-H facets as n{complement}.
Usage: python3 cert11_par.py [max_states]"""
import sys, os, json, glob, itertools, collections
from fractions import Fraction as Fr
import numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p356'))
import lib364
from fliplib import Setting
N = 10; k = 4; K2 = 16; ALL = (1 << N) - 1; S = Setting(N); MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 300
def bl(x): return [v for v in range(N) if x >> v & 1]
def qmask(vs): return sum(1 << v for v in vs)
XN, YN = {}, {}
for s in range(1, k + 1):
    for t in range(s + 1, k + 1):
        XN[qmask([2*s, 2*t-1, 2*t, 2*t+1])] = f'X({s},{t})'; YN[qmask([2*s-2, 2*s-1, 2*s, 2*t+1])] = f'Y({s},{t})'
def fname(Q, pairs):
    if Q in pairs: return '(%d,%d)' % pairs[Q][0]
    return XN.get(Q) or YN.get(Q) or 'n' + ''.join(map(str, bl(Q)))
def facename(a, b): return f'W({(a+1)//2})' if b - a == 3 else f'B({(a+1)//2},{b//2})'
states = []
for f in sorted(glob.glob(os.path.join(H_, 'out', 'walks', 'walk_V11_*.json'))):
    for d in json.load(open(f))['tight']:
        if d['U'] > K2: states.append(d)
seen = set(); uniq = []
for d in sorted(states, key=lambda d: (-d['v'], -d['U'])):
    g = np.array(d['g']); key = tuple(sorted(Q for Q in (qmask(c) for c in itertools.combinations(range(N), 4)) if lib364.crossing(g, tuple(bl(Q)))))
    if key in seen: continue
    seen.add(key); uniq.append(d)
    if len(uniq) >= MAX: break
out = []; lines = ['# P365: exact parity-face certificates at V = 11 (k^2 = 16) for the hardest stored walk states (U > 16).',
  '# Tiles C(s,t) = {2s-1,2s} x {2t,2t+1} (nominal 2), singletons S(s) = (2s-1,2s+1) (nominal 1). Faces W(s) = T(2s-1,2s+2), B(s,t) = T(2s-1,2t).',
  '# Facets: (i,j) crossing pair; X(s,t) = facet with complement {2s} u {2t-1,2t,2t+1} (shared by B(s,t), B(s+1,t)); Y(s,t) = complement',
  '# {2s-2,2s-1,2s} u {2t+1} (shared by B(s,t), B(s,t+1)); n.... = private non-H facet (complement listed). Relation = 4 facets in cyclic order',
  '# around the face with alternating signs: |eta1 - eta2 + eta3 - eta4| <= 2.  cost = 2*sum(mu) + sum|residual|.', '']
fails = 0; dens = collections.Counter(); kinds = collections.Counter()
for n_, d in enumerate(uniq):
    g = np.array(d['g']); sol = lib364.solve(g, 'par'); pairs, rels, meta, mu = sol['pairs'], sol['rels'], sol['meta'], sol['mu']
    # full Gale complex and sphere orientation
    Qs = [qmask(c) for c in itertools.combinations(range(N), 4) if lib364.crossing(g, c)]
    fac = sorted(ALL ^ Q for Q in Qs); A = S.analyse(set(fac)); fl = A['facets']; pos = {F: t for t, F in enumerate(fl)}
    agree = [A['iota'][ALL ^ Q] == s for Q, (_, s) in pairs.items()]
    eps = 1 if all(agree) else (-1 if not any(agree) else None)
    assert eps is not None, 'iota not a global sign multiple'
    best = None
    for den in (1, 2, 3, 4, 6, 12, 60):
        res = collections.defaultdict(Fr)
        for Q, (_, s) in pairs.items(): res[Q] = Fr(s)
        cost = Fr(0); used = []
        for r, q in enumerate(rels):
            for sg, m in ((1, mu[2*r]), (-1, mu[2*r+1])):
                if m > 1e-9:
                    mf = Fr(m).limit_denominator(den)
                    if mf == 0: continue
                    cost += 2 * mf; used.append((meta[r], sg, mf, q))
                    for p, Q in enumerate(q): res[Q] -= mf * sg * (-1) ** p
        cost += sum(abs(x) for x in res.values())
        if best is None or cost < best[0]: best = (cost, used, res)
        if cost <= sol['val'] + 1e-9: break
    cost, used, res = best
    if cost > K2: fails += 1
    for (_, _, mf, _) in used: dens[mf.denominator] += 1
    for (ab, *_ ) in used: kinds[facename(*ab)[0]] += 1
    out.append(dict(src=f"P365 parity LP, walk state (v={d['v']}, U={d['U']})", U=len(pairs), lp=str(round(sol['val'], 6)), cost=str(cost), facets=fl,
                    relations=[dict(q=[pos[ALL ^ Q] for Q in q], s=eps * sg, mu=str(mf), a=a, b=b) for (a, b), sg, mf, q in used], g=d['g']))
    if n_ < 120:
        lines.append(f"## {n_+1}. U = {len(pairs)}, parity LP = {sol['val']:.3f}, exact cost = {cost}")
        trow = []
        for name, q, nom in lib364.tiles(k):
            cr = [p for p in q if lib364.mask(*p) in pairs]
            sig = ''.join('+' if pairs[lib364.mask(*p)][1] > 0 else '-' for p in cr)
            lab = f'C({name[1]},{name[2]})' if name[0] == 'C' else f'S({name[1]})'
            if len(cr) != nom: trow.append(f'{lab}:{len(cr)}/{nom}[{sig}]')
        lines.append('   off-nominal tiles (crossings/nominal [iota of the crossing pairs]): ' + (', '.join(trow) if trow else 'none'))
        for (a, b), sg, mf, q in sorted(used):
            lines.append(f"   rel {facename(a, b):7s} mu={str(mf):4s} " + ' '.join(('+' if sg * (-1) ** p > 0 else '-') + fname(Q, pairs) for p, Q in enumerate(q)))
        rr = ' '.join(f'{v}*{fname(Q, pairs)}' for Q, v in res.items() if v != 0)
        lines.append('   residual: ' + (rr or '0')); lines.append('')
json.dump(out, open(os.path.join(H_, 'out', 'cert_V11_par.json'), 'w'))
open(os.path.join(H_, 'readable_V11_par.txt'), 'w').write('\n'.join(lines))
print('states', len(uniq), 'cost > 16:', fails, 'max cost', max(Fr(c['cost']) for c in out), 'denominators', dict(dens), 'relations by face kind', dict(kinds))
