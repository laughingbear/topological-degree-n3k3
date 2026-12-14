
"""P417 PH5 (POST-HOC): (E_LP) on real paths of any size, exact certificate.  LP: eta in [-1,1], every cell, every 4 members in cyclic
order: |eta_p - eta_q + eta_r - eta_s| <= 2.  Objective X = sum iota*eta over crossing pairs.  The HiGHS dual y is rounded to rationals and
the bound 2 sum(y) + ||c - A^T y||_1 is evaluated in Fractions (valid for every y >= 0).
usage: python lp417c.py MATHLAB LOG SET [SET...]   SET = p407k5 | p408k5 | p408k6 | games | file:PATH"""
import sys, os, json, itertools, time, collections
from fractions import Fraction as Fr
MY = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(MY, '..', 'ref17'))
from core17 import Chi, crossing, parse_g, load_list
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
ML, LOGP = sys.argv[1], sys.argv[2]; out = open(LOGP, 'a')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
P('# cmd: ' + ' '.join(sys.argv))
QUADS = {m: list(itertools.combinations(range(m), 4)) for m in range(4, 16)}
def cells_fast(chi):
    """cells with >= 4 positive members: for each 6-set, members via complements; cyclic order by the share-3-labels graph"""
    pos = chi.positive(); N = chi.N; res = []
    bypair = collections.defaultdict(list)
    for T in itertools.combinations(range(N), 6):
        mem = [(S, tuple(x for x in T if x not in S)) for S in itertools.combinations(T, 4) if S in pos]
        if len(mem) < 4: continue
        nb = {S: [R for R, cr in mem if R != S and len(set(c) & set(cr)) == 1] for S, c in mem}
        assert all(len(v) == 2 for v in nb.values()), 'cell not 2-regular'
        order = [mem[0][0]]; prev = None; cur = mem[0][0]
        while True:
            nxt = [R for R in nb[cur] if R != prev][0]
            if nxt == order[0]: break
            order.append(nxt); prev, cur = cur, nxt
        assert len(order) == len(mem), 'cell not one cycle'
        res.append(order)
    return pos, res
def e_lp(G, tlim=600):
    t0 = time.time(); chi = Chi.from_G(G); H, _ = crossing(chi); U = len(H); N = len(G); k = (N - 2) // 2; B = sum((j - 1) // 2 for j in range(3, N))
    if U <= B: return dict(U=U, B=B, lp=float(U), exact=Fr(U), rows=0, sec=time.time() - t0, trivial=True)
    pos, cells = cells_fast(chi); ps = sorted(pos); ix = {S: q for q, S in enumerate(ps)}; ri = []; ci = []; da = []; rows = []; r = 0
    for cyc in cells:
        idx = [ix[S] for S in cyc]
        for quad in QUADS[len(cyc)]:
            for sg in (1, -1):
                for qq, v in zip(quad, (1, -1, 1, -1)): ri.append(r); ci.append(idx[qq]); da.append(sg * v)
                rows.append((sg, tuple(idx[qq] for qq in quad))); r += 1
    c = np.zeros(len(ps))
    for S, io in H.items(): c[ix[S]] = -io
    A = csr_matrix((da, (ri, ci)), shape=(r, len(ps)))
    res = linprog(c, A_ub=A, b_ub=np.full(r, 2.0), bounds=[(-1, 1)] * len(ps), method='highs', options=dict(time_limit=tlim))
    if res.status != 0: return dict(U=U, B=B, lp=None, exact=None, rows=r, sec=time.time() - t0, trivial=False)
    y = -res.ineqlin.marginals; resid = [Fr(0)] * len(ps); tot = Fr(0); used = 0
    for S, io in H.items(): resid[ix[S]] += io
    for rr in np.nonzero(y > 1e-9)[0]:
        yr = Fr(float(y[rr])).limit_denominator(64); sg, quad = rows[rr]; tot += yr; used += 1
        for qi, v in zip(quad, (1, -1, 1, -1)): resid[qi] -= yr * sg * v
    return dict(U=U, B=B, lp=-res.fun, exact=2 * tot + sum(abs(x) for x in resid), rows=r, used=used, sec=time.time() - t0, trivial=False)
for SET in sys.argv[3:]:
    if SET == 'games':
        items = [(nm, parse_g(json.load(open(os.path.join(ML, f)))['g'])) for nm, f in (('K6', 'p398/out/kill398_k6.json'), ('game2_k7', 'p404/out/g2cert_k7.json'),
                 ('game2_k8', 'p404/out/g2cert_k8.json'), ('game3_k9', 'p404/out/g3cert_k9.json'), ('K9c0', 'p404/out/g1cert_K9c0.json'), ('s911', 'p404/out/g1cert_s911.json'),
                 ('s912', 'p404/out/g1cert_s912.json'), ('s913', 'p404/out/g1cert_s913.json'), ('s914', 'p404/out/g1cert_s914.json'))]
    else:
        src, k = SET[:4], SET[4:]
        items = [('%s #%d' % (SET, q), parse_g(d['g'])) for q, d in enumerate(load_list(os.path.join(ML, '%s/out/samples%s_%s.json' % (src, src[1:], k))))]
    hist = collections.Counter(); worst = None; nlp = 0; ncert = 0; nfail = 0
    for name, G in items:
        d = e_lp(G)
        if d['exact'] is None: nfail += 1; P('   %s: LP not solved in the time limit (U %d, rows %d, %.0f s)' % (name, d['U'], d['rows'], d['sec'])); continue
        ex = d['exact'] - d['B']; hist[str(ex)] += 1; nlp += not d['trivial']; ncert += (not d['trivial']) and abs(float(d['exact']) - d['lp']) < 1e-6
        if worst is None or ex > worst[0]: worst = (ex, name, d['U'])
        if SET == 'games' or ex > 0: P('   %s: N %d U %d k^2 %d | LP float %.4f | exact certified bound %s | rows %d, certificate rows %s, %.0f s %s' % (name, len(G), d['U'], d['B'], d['lp'], d['exact'], d['rows'], d.get('used'), d['sec'], 'EXCESS' if ex > 0 else ''))
    P('%s: %d paths, LPs needed %d (certificate = LP float on %d), unsolved %d; max exact certified bound - k^2 = %s at %s; histogram %s' % (SET, len(items), nlp, ncert, nfail,
      worst[0] if worst else None, worst[1:] if worst else None, dict(sorted(hist.items(), key=lambda kv: Fr(kv[0])))))
