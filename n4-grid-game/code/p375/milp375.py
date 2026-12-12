"""P375: dual of the sign-restricted Lagrangian, with the prices tau_Q as variables.
For fixed prices the dual of a split-face LP is: min 2*sum(mu) + sum|r|, sum_q mu_q sigma_q a_q(F) + r_F = c_F per facet copy, with
c = iota on crossing H-facets (singletons coupled: one row summed over both windows), c = lambda_{f,Q} = -tau_Q D_Q (lower) or
+tau_Q D_Q (upper) on the copies of a shared X/Y facet Q, c = 0 on private facets.  This is linear in (mu, r, tau) jointly, so
  mode lp    : tau in [0,1], mu >= 0 real              -> equals the sign-restricted bound UBs (= parity LP on all data so far)
  mode tau01 : tau in {0,1}, mu >= 0 real              -> are 0/1 prices enough?
  mode pack  : tau in {0,1}, mu >= 0 integer           -> integral packings with 0/1 prices (a P''' analogue)
usage: python3 milp375.py OUT.json OUT.log MODE INPUT.json[,...] [--every n] [--max n]"""
import sys, os, json, itertools, collections
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import price375 as PR
C = PR.C; R = PR.R
ARGV = list(sys.argv)

def solve(chi, N, mode):
    k = (N - 2) // 2
    lab = C.use_chirotope(chi, N)
    cp = R.crossing_pairs(lab); io = {R.S(*p): R.iota(lab, *p) for p in cp}
    faces = R.parity_faces(k)
    cyc = {f: [R.Qmask_of_edge(R.T_of(*f), e) for e in R.cycle_from_path(lab, R.T_of(*f))] for f in faces}
    owners = collections.defaultdict(list)
    for f, c in cyc.items():
        for Q in c: owners[Q].append(f)
    iswin = lambda f: f[1] - f[0] == 3
    shared = lambda Q: len(owners[Q]) == 2 and not all(iswin(x) for x in owners[Q])
    def D_of(Q):
        f1, f2 = owners[Q]
        if f1[1] == f2[1]:
            b = f1[1]; return R.sgn(R.det3(lab[b - 1], lab[b], lab[b + 1])), min(f1, f2)
        a = f1[0]; return R.sgn(R.det3(lab[a - 1], lab[a], lab[a + 1])), min(f1, f2, key=lambda f: f[1])
    rowid = {}
    def row(Q, f):
        return rowid.setdefault((Q, f) if shared(Q) else Q, len(rowid))
    for f in faces:
        for Q in cyc[f]: row(Q, f)
    nrow = len(rowid)
    rels = []
    for f in faces:
        c = cyc[f]
        for sub in itertools.combinations(range(len(c)), 4):
            for sg in (1, -1):
                rels.append([(row(c[s], f), sg * (-1) ** p) for p, s in enumerate(sub)])
    sh = sorted({Q for Q in owners if shared(Q)})
    nmu, nr = len(rels), nrow
    # variables: mu (nmu), u (nr), v (nr), tau (len(sh))
    ntau = len(sh); nvar = nmu + 2 * nr + ntau
    rr, cc, vv = [], [], []
    for j, rel in enumerate(rels):
        for i, a in rel:
            rr.append(i); cc.append(j); vv.append(a)
    for i in range(nr):
        rr += [i, i]; cc += [nmu + i, nmu + nr + i]; vv += [1.0, -1.0]
    rhs = np.zeros(nr)
    for key, i in rowid.items():
        Q = key[0] if isinstance(key, tuple) else key
        if Q in io:
            rhs[i] = io[Q]
    for t, Q in enumerate(sh):
        D, lower = D_of(Q)
        for f in owners[Q]:
            i = rowid[(Q, f)]
            # row: sum mu a + u - v - lambda(tau) = 0, lambda = -tau D (lower) / +tau D (upper)
            rr.append(i); cc.append(nmu + 2 * nr + t); vv.append(D if f == lower else -D)
    A = coo_matrix((vv, (rr, cc)), shape=(nr, nvar)).tocsr()
    cost = np.concatenate([2 * np.ones(nmu), np.ones(2 * nr), np.zeros(ntau)])
    integ = np.zeros(nvar)
    if mode in ('tau01', 'pack'):
        integ[nmu + 2 * nr:] = 1
    if mode == 'pack':
        integ[:nmu] = 1
    lb = np.zeros(nvar); ub = np.full(nvar, np.inf); ub[nmu + 2 * nr:] = 1
    res = milp(cost, constraints=LinearConstraint(A, rhs, rhs), integrality=integ, bounds=Bounds(lb, ub),
               options=dict(time_limit=120))
    if res.x is None:
        return k, None, None
    tau = res.x[nmu + 2 * nr:]
    return k, float(res.fun), dict(ntau=ntau, n1=int(np.sum(tau > 0.999)), nfrac=int(np.sum((tau > 1e-6) & (tau < 0.999))),
                                   status=int(res.status))

if __name__ == '__main__':
    args = sys.argv[1:]; every = 1; mx = 10 ** 9
    if '--every' in args:
        i = args.index('--every'); every = int(args[i + 1]); del args[i:i + 2]
    if '--max' in args:
        i = args.index('--max'); mx = int(args[i + 1]); del args[i:i + 2]
    outj, outl, mode, spec = args
    states = PR.load(spec, every, mx)
    tal = collections.Counter(); rows = []
    for st in states:
        chi = C.chirotope_of(st['g']) if 'g' in st else np.array(st['chi'], dtype=np.int8)
        N = len(st['g']) if 'g' in st else st['N']
        k, val, info = solve(chi, N, mode)
        lab = C.use_chirotope(chi, N); lp, U = R.family_lp_from_path(lab, R.parity_faces(k))
        V = N + 1; K2 = k * k
        tal['V=%d states' % V] += 1
        if val is None:
            tal['V=%d FAILED/timeout' % V] += 1; continue
        tal['V=%d %s value <= k^2' % (V, mode)] += val <= K2 + 1e-6
        tal['V=%d %s value = LP' % (V, mode)] += abs(val - lp) < 1e-6
        tal['V=%d %s value - LP max' % (V, mode)] = max(tal.get('V=%d %s value - LP max' % (V, mode), -9), round(val - lp, 3))
        tal['V=%d %s value - k^2 max' % (V, mode)] = max(tal.get('V=%d %s value - k^2 max' % (V, mode), -99), round(val - K2, 3))
        tal['V=%d fractional tau used' % V] += info['nfrac'] > 0
        rows.append(dict(V=V, k=k, LP=round(lp, 6), val=round(val, 6), info=info, src=st['src']))
    json.dump(rows, open(outj, 'w'))
    with open(outl, 'w') as fh:
        fh.write('# command: python3 %s\n' % ' '.join(ARGV))
        for kk in sorted(tal): fh.write('%s: %s\n' % (kk, tal[kk]))
    print(open(outl).read()[:5000])
