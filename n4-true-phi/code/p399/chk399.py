"""P399: classify the batch-14 k = 9 counterexample. (a) game (reviewed DP) and parity LP (reviewed I.parity_lp) on each certificate
path, signs from decimal-exact rationals; (b) Phi_true = max over heights of X(h) = sum_crossing iota * sign(alpha . h) (2D model,
batch-4 reviewed), by a MILP (HiGHS) with margin delta, every optimum re-evaluated in exact rational arithmetic (certified lower bound).
usage: python chk399.py CERT.json OUT.json LOG [CONTROL_NAMES comma]"""
import sys, os, json, time, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p398'))
import pre398 as P
W, I, C = P.W, P.I, P.C

def det3(a, b, c):
    return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])

def exact_vec(G, N):
    T = C.tix(N); out = np.zeros(len(T), dtype=np.int8)
    for (a, b, c), i in T.items():
        d = det3(G[a], G[b], G[c]); assert d != 0; out[i] = 1 if d > 0 else -1
    return out

def pairs(G):
    """2D model (referee-batch4/model2d.pair_table), exact: crossing pairs (i,j), alpha (positive-normalised), iota = -sigma"""
    n = len(G) - 1; out = []
    for i in range(1, n + 1):
        for j in range(i + 2, n + 1):
            a, b, c, d = G[i - 1], G[i], G[j - 1], G[j]
            dep = [det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c)]
            sg = [1 if x > 0 else -1 for x in dep]
            if all(s == sg[0] for s in sg):
                sigma = sg[0]; out.append(((i, j), [sigma * x for x in dep], -sigma))
    return out

def X_exact(prs, h):
    X = 0; zero = 0
    for (i, j), al, io in prs:
        l = al[0] * h[i - 1] + al[1] * h[i] + al[2] * h[j - 1] + al[3] * h[j]
        if l == 0: zero += 1; continue
        X += io * (1 if l > 0 else -1)
    return X, zero

def milp_max(prs, N, delta, tlim=120):
    m = len(prs); nv = N + m
    c = np.zeros(nv); A = np.zeros((2 * m, nv)); lo = np.full(2 * m, -np.inf); hi = np.full(2 * m, np.inf)
    for p, ((i, j), al, io) in enumerate(prs):
        a = np.array([float(x) for x in al]); a = a / np.abs(a).sum()
        for q, idx in enumerate((i - 1, i, j - 1, j)): A[2 * p, idx] += a[q]; A[2 * p + 1, idx] += a[q]
        Mbig = 1.0 + delta
        A[2 * p, N + p] = -Mbig; lo[2 * p] = delta - Mbig          # l - M z >= delta - M
        A[2 * p + 1, N + p] = -Mbig; hi[2 * p + 1] = -delta         # l - M z <= -delta
        c[N + p] = -2 * io                                          # maximise sum io (2z - 1)
    integ = np.r_[np.zeros(N), np.ones(m)]
    b = Bounds(np.r_[-np.ones(N), np.zeros(m)], np.r_[np.ones(N), np.ones(m)])
    res = milp(c, constraints=LinearConstraint(A, lo, hi), integrality=integ, bounds=b, options=dict(time_limit=tlim, mip_rel_gap=0))
    const = -sum(io for _, _, io in prs)
    val = None if res.x is None else -res.fun + const
    return res, val, (res.x[:N] if res.x is not None else None)

def classify(G, N, tag, L, deltas=(1e-4, 1e-6)):
    vec = exact_vec(G, N); k = (N - 2) // 2
    chi = W.FastChi(N, vec, C.tix(N)); Gd = I.build(chi); Gd['chi'] = chi; A = I.abstract(Gd)
    game = int(I.game_dp(A, k, W.BT, W.WT)); phiP = I.parity_lp(Gd)
    prs = pairs(G); U = len(prs); out = dict(tag=tag, N=N, k=k, k2=k * k, game=game, phiP=round(phiP, 6), U=U, sum_iota=sum(io for _, _, io in prs))
    for dl in deltas:
        t = time.time(); res, val, h = milp_max(prs, N, dl)
        hq = [Fr(float(x)).limit_denominator(10**9) for x in h]; Xe, zero = X_exact(prs, hq)
        out['milp_%g' % dl] = dict(status=int(res.status), msg=str(res.message)[:60], milp_val=None if val is None else round(val, 6),
                                   mip_gap=getattr(res, 'mip_gap', None), X_exact_at_h=Xe, zero_forms=zero, secs=round(time.time() - t, 1),
                                   h=[str(x) for x in hq])
    L('%s: k %d game %d Phi_P %.6f U %d | MILP(1e-4) %s exact X(h) %s | MILP(1e-6) %s exact X(h) %s' % (tag, k, game, phiP, U,
      out['milp_0.0001']['milp_val'], out['milp_0.0001']['X_exact_at_h'], out['milp_1e-06']['milp_val'], out['milp_1e-06']['X_exact_at_h']))
    return out

if __name__ == '__main__':
    certf, outj, logf = sys.argv[1:4]; ctrl = sys.argv[4].split(',') if len(sys.argv) > 4 else []
    Lf = open(logf, 'w')
    def L(s): Lf.write(s + '\n'); Lf.flush(); print(s, flush=True)
    L('# command: python p399/chk399.py ' + ' '.join(sys.argv[1:]))
    res = dict(argv=sys.argv, certs=[], controls=[])
    if ctrl:
        items, _ = P.load(['census', 'bound', 'ref', 'p393', 'peel']); by = {x['name']: x for x in items}
        for nm in ctrl:
            x = by[nm]; G = [[Fr(float(v)) for v in p] for p in x['g']]
            res['controls'].append(classify(G, x['N'], 'control ' + nm, L))
    for ci, ce in enumerate(json.load(open(certf))['certs']):
        G = [[Fr(s) for s in p] for p in ce['g']]
        res['certs'].append(classify(G, ce['N'], 'cert %d' % ci, L))
    json.dump(res, open(outj, 'w'), indent=1); Lf.close()
