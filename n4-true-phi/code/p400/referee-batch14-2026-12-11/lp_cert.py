"""Exact lower-bound certificate for the parity LP Phi_P (own construction of the LP; reviewed item3 parity_lp used as a cross-check).
Phi_P = max sum_{H} iota_H eta_H  over eta in [-1,1]^{facets on parity face cycles}, subject to, on every parity face cycle
(facets in cyclic order e_0..e_{m-1}) and every i<j<l<n:  |eta_i - eta_j + eta_l - eta_n| <= 2.
H = crossing pairs S_ij (2 <= j - i ... i.e. every crossing 4-set {i-1,i,j-1,j}, 1 <= i, i+2 <= j <= N-1), iota = -chi(i, j-1, j).
A feasible eta with rational entries is found by HiGHS, rounded, and verified EXACTLY (Fractions); its objective is a certified
lower bound on Phi_P.  Conjecture P (project docs): Phi_P <= k^2 for every generic open path.
usage: python3 lp_cert.py PKG CERT.json OUT.json LOG [census indices for a sanity comparison]"""
import sys, os, json, itertools, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import ownlib as O
PKG, CERT, OUTJ, LOGF = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
SAN = [int(x) for x in sys.argv[5].split(',')] if len(sys.argv) > 5 else []
LOG = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python3 lp_cert.py ' + ' '.join(sys.argv[1:]))

def cyclic_order(T, facets):
    """facets of a face with labels T, each = T minus an edge {u,v}; order the edges into one cycle"""
    edges = [tuple(sorted(set(T) - set(Q))) for Q in facets]
    if not edges: return []
    adj = collections.defaultdict(list)
    for e in edges:
        adj[e[0]].append(e); adj[e[1]].append(e)
    assert all(len(v) == 2 for v in adj.values()), 'not 2-regular'
    order = [edges[0]]; cur = edges[0][1]; used = {edges[0]}
    while len(order) < len(edges):
        nxt = [e for e in adj[cur] if e not in used]
        assert nxt, 'more than one cycle'
        e = nxt[0]; used.add(e); order.append(e); cur = e[0] if e[1] == cur else e[1]
    assert cur == edges[0][0], 'not closed'
    return [frozenset(T) - set(e) for e in order]

def build_lp(C):
    N = C.shape[0]; k = (N - 2) // 2; S = O.State(C)
    H = {}
    for i in range(1, N):
        for j in range(i + 2, N):
            Q = O.Sset(i, j)
            if O.crossing(C, Q): H[Q] = -int(C[i, j - 1, j])
    var = {}; rows = []
    for f in S.faces:
        cyc = cyclic_order(O.face_labels(f), S.cyc[f])
        ix = [var.setdefault(Q, len(var)) for Q in cyc]
        for sub in itertools.combinations(range(len(ix)), 4):
            rows.append([(ix[s], (-1) ** p) for p, s in enumerate(sub)])
    assert all(Q in var for Q in H), 'an H-facet lies on no parity face cycle'
    return k, H, var, rows

def solve(C):
    k, H, var, rows = build_lp(C); n = len(var)
    c = np.zeros(n)
    for Q, io in H.items(): c[var[Q]] = -io
    rr, cc, vv = [], [], []
    for r, row in enumerate(rows):
        for j, s in row: rr += [2 * r, 2 * r + 1]; cc += [j, j]; vv += [s, -s]
    A = coo_matrix((vv, (rr, cc)), shape=(2 * len(rows), n)).tocsr()
    res = linprog(c, A_ub=A, b_ub=2 * np.ones(2 * len(rows)), bounds=[(-1, 1)] * n, method='highs')
    assert res.status == 0
    eta = [Fr(float(x)).limit_denominator(12) for x in res.x]
    ok = all(-1 <= e <= 1 for e in eta) and all(abs(sum(s * eta[j] for j, s in row)) <= 2 for row in rows)
    obj = sum(io * eta[var[Q]] for Q, io in H.items())
    # dual bound from HiGHS (float) for information
    return dict(k=k, k2=k * k, lp_float=-res.fun, eta_feasible_exact=ok, objective_exact=obj, nvar=n, nrows=len(rows), nH=len(H),
                eta={'%s' % sorted(Q): str(eta[i]) for Q, i in var.items()})

out = []
for i, cert in enumerate(json.load(open(CERT))['certs']):
    C = O.chi_from_coords([[Fr(x) for x in p] for p in cert['g']]); r = solve(C)
    log('cert %d: k %d  HiGHS LP %.6f  exact feasible eta: %s  exact objective %s  k^2 %d  ->  Phi_P - k^2 >= %s  (vars %d, H %d, rows %d)'
        % (i, r['k'], r['lp_float'], r['eta_feasible_exact'], r['objective_exact'], r['k2'], r['objective_exact'] - r['k2'], r['nvar'], r['nH'], r['nrows']))
    out.append(dict(cert=i, **{kk: (str(v) if isinstance(v, Fr) else v) for kk, v in r.items()}))
if SAN:
    sys.path.insert(0, os.path.join(PKG, 'code', 'ref10'))
    import rlib10 as RL, item3_game_vs_lp as I
    cen = json.load(open(os.path.join(PKG, 'data/census385_states.json')))['kept']
    for i in SAN:
        r0 = cen[i]; v = json.loads(r0['chi']) if isinstance(r0['chi'], str) else r0['chi']; N = int(r0['N'])
        C = O.chi_from_vec(v, N); r = solve(C)
        chi = RL.Chi(N, {tr: int(C[tr]) for tr in itertools.combinations(range(N), 3)}); G = I.build(chi); G['chi'] = chi
        log('sanity census#%d (%s): own LP %.6f, reviewed parity_lp %.6f, k^2 %d, exact objective of rounded eta %s (feasible %s)'
            % (i, r0['set'], r['lp_float'], I.parity_lp(G), r['k2'], r['objective_exact'], r['eta_feasible_exact']))
json.dump(out, open(OUTJ, 'w'))
