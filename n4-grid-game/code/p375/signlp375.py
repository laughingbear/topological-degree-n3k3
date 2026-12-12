"""P375: the SIGN-RESTRICTED Lagrangian bound.  Prices on shared X/Y facets restricted to the sign law, lambda_lower = -tau*D_Q,
lambda_upper = +tau*D_Q, tau_Q in [0, 1] chosen optimally per facet.  By LP duality this equals
   UBs = max  sum_H iota eta_H + sum_Q z_Q   s.t. every face relation |a_q(eta)| <= 2 on split copies, |eta| <= 1,
              z_Q <= 0,  z_Q <= D_Q * (eta_upper(Q) - eta_lower(Q))         (singletons stay coupled)
UBs >= parity LP (tau free in R would give the LP itself).  If UBs = LP everywhere, sign-law prices with |tau| <= 1 suffice.
The optimal tau_Q are the duals of the z-constraints; they are tabulated by facet class:
  kind X/Y, partner B/W, anchored in lower / upper face (Q has a touching crossing H-facet next to it on that face's cycle).
usage: python3 signlp375.py OUT.json OUT.log INPUT.json[,...] [--every n] [--max n]"""
import sys, os, json, itertools, collections
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import price375 as PR
C = PR.C; R = PR.R
ARGV = list(sys.argv)

def analyse(chi, N):
    k = (N - 2) // 2
    lab = C.use_chirotope(chi, N)
    cp = R.crossing_pairs(lab); io = {R.S(*p): R.iota(lab, *p) for p in cp}
    faces = R.parity_faces(k)
    edges = {f: R.cycle_from_path(lab, R.T_of(*f)) for f in faces}
    cyc = {f: [R.Qmask_of_edge(R.T_of(*f), e) for e in edges[f]] for f in faces}
    Ec = {f: {R.Qmask_of_edge(R.T_of(*f), e): set(e) for e in edges[f]} for f in faces}
    owners = collections.defaultdict(list)
    for f, c in cyc.items():
        for Q in c: owners[Q].append(f)
    iswin = lambda f: f[1] - f[0] == 3
    shared = lambda Q: len(owners[Q]) == 2 and not all(iswin(x) for x in owners[Q])
    def D_of(Q):
        f1, f2 = owners[Q]
        if f1[1] == f2[1]:
            b = f1[1]; return R.sgn(R.det3(lab[b - 1], lab[b], lab[b + 1])), min(f1, f2), 'X'
        a = f1[0]; return R.sgn(R.det3(lab[a - 1], lab[a], lab[a + 1])), min(f1, f2, key=lambda f: f[1]), 'Y'
    def ftype(f):
        a, bb = f
        if iswin(f):
            s_ = (a + 1) // 2
            return 'W%d/%d' % (sum(R.S(*p) in io for p in PR.tile_pairs(s_, s_ + 1)), sum(R.S(*p) in io for p in [(a, a + 2), (a + 2, a + 4)]))
        return 'B%d' % sum(R.S(*p) in io for p in PR.tile_pairs((a + 1) // 2, bb // 2))
    keymap = {}
    def key(Q, f):
        return keymap.setdefault((Q, f) if shared(Q) else Q, len(keymap))
    rows, cols, vals, b = [], [], [], []
    r = 0
    for f in faces:
        c = [key(Q, f) for Q in cyc[f]]
        for sub in itertools.combinations(range(len(c)), 4):
            for sgn in (1, -1):
                for p, s in enumerate(sub):
                    rows.append(r); cols.append(c[s]); vals.append(sgn * (-1) ** p)
                b.append(2.0); r += 1
    nv = len(keymap)
    obj = np.zeros(nv)
    for f in faces:
        for Q in cyc[f]:
            if Q in io: obj[key(Q, f)] = io[Q]
    sh = sorted({Q for Q in owners if shared(Q)})
    zinfo = []
    for t, Q in enumerate(sh):
        D, lower, kind = D_of(Q); upper = [x for x in owners[Q] if x != lower][0]
        zi = nv + t
        # z - D*(eta_up - eta_low) <= 0
        rows += [r, r, r]; cols += [zi, key(Q, upper), key(Q, lower)]; vals += [1.0, -D, D]; b.append(0.0); r += 1
        def anch(f):
            c = cyc[f]; return any(x in io and Ec[f][x] & Ec[f][Q] for x in c)   # some touching crossing H on the cycle
        zinfo.append(dict(kind=kind, partner='W' if iswin(upper) or iswin(lower) else 'B', anch_lo=anch(lower), anch_up=anch(upper),
                          t_lo=ftype(lower), t_up=ftype(upper)))
    nz = len(sh)
    A = coo_matrix((vals, (rows, cols)), shape=(r, nv + nz)).tocsr()
    cvec = -np.concatenate([obj, np.ones(nz)])
    res = linprog(cvec, A_ub=A, b_ub=np.array(b), bounds=[(-1, 1)] * nv + [(None, 0)] * nz, method='highs')
    assert res.status == 0, res.message
    ubs = -res.fun
    lam = -res.ineqlin.marginals[r - nz:] if nz else np.zeros(0)      # tau_Q (dual of the z rows), in [0, 1]
    for zi_, t in zip(zinfo, lam):
        zi_['tau'] = round(float(t), 4)
    return k, ubs, zinfo

if __name__ == '__main__':
    args = sys.argv[1:]; every = 1; mx = 10 ** 9
    if '--every' in args:
        i = args.index('--every'); every = int(args[i + 1]); del args[i:i + 2]
    if '--max' in args:
        i = args.index('--max'); mx = int(args[i + 1]); del args[i:i + 2]
    outj, outl, spec = args
    states = PR.load(spec, every, mx)
    tal = collections.Counter(); tautab = collections.Counter(); rows = []
    for st in states:
        chi = C.chirotope_of(st['g']) if 'g' in st else np.array(st['chi'], dtype=np.int8)
        N = len(st['g']) if 'g' in st else st['N']
        k, ubs, zi = analyse(chi, N)
        lab = C.use_chirotope(chi, N); lp, U = R.family_lp_from_path(lab, R.parity_faces(k))
        V = N + 1; K2 = k * k
        tal['V=%d states' % V] += 1
        tal['V=%d UBs = LP' % V] += abs(ubs - lp) < 1e-6
        tal['V=%d UBs <= k^2' % V] += ubs <= K2 + 1e-6
        tal['V=%d UBs - LP max' % V] = max(tal.get('V=%d UBs - LP max' % V, -9), round(ubs - lp, 3))
        for z in zi:
            tautab['%s lo=%s up=%s tau=%s' % (z['kind'], z['t_lo'], z['t_up'],
                   '0' if z['tau'] < 1e-6 else '1' if z['tau'] > 1 - 1e-6 else 'frac')] += 1
        rows.append(dict(V=V, k=k, LP=round(lp, 6), UBs=round(ubs, 6), z=zi, src=st['src']))
    json.dump(rows, open(outj, 'w'))
    with open(outl, 'w') as fh:
        fh.write('# command: python3 %s\n' % ' '.join(ARGV))
        for kk in sorted(tal): fh.write('%s: %s\n' % (kk, tal[kk]))
        fh.write('# optimal tau by facet class:\n')
        for kk in sorted(tautab): fh.write('%s: %d\n' % (kk, tautab[kk]))
    print(open(outl).read()[:6000])
