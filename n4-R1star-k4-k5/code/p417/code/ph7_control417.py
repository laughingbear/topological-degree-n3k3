
"""P417 PH7 (POST-HOC control): LP certified bound (always solved) vs stored exact Phi_true on the 600 sample paths; vs exact Phi_edge (bb417) at k = 4;
certificate rows by number of crossing members.  usage: python ph7_control417.py MATHLAB LOG"""
import sys, os, json, glob, itertools, collections
from fractions import Fraction as Fr
MY = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, MY); sys.path.insert(0, os.path.join(MY, '..', 'ref17'))
ML, LOGP = sys.argv[1], sys.argv[2]
sys.argv = ['lp417c.py', ML, LOGP + '.lp417c_import']        # lp417c runs no set when none is named
import lp417c, bblib417
from core17 import Chi, crossing, parse_g, load_list
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
out = open(LOGP, 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
P('# cmd: ph7_control417.py %s %s' % (ML, LOGP))
def lp_full(G):
    chi = Chi.from_G(G); H, _ = crossing(chi); pos, cells = lp417c.cells_fast(chi); ps = sorted(pos); ix = {S: q for q, S in enumerate(ps)}; ri = []; ci = []; da = []; rows = []; r = 0
    for cyc in cells:
        idx = [ix[S] for S in cyc]
        for quad in lp417c.QUADS[len(cyc)]:
            for sg in (1, -1):
                for qq, v in zip(quad, (1, -1, 1, -1)): ri.append(r); ci.append(idx[qq]); da.append(sg * v)
                rows.append((sg, tuple(cyc[qq] for qq in quad))); r += 1
    if not ps: return 0.0, Fr(0), [], H
    c = np.zeros(len(ps))
    for S, io in H.items(): c[ix[S]] = -io
    if r == 0: return float(len(H)), Fr(len(H)), [], H
    res = linprog(c, A_ub=csr_matrix((da, (ri, ci)), shape=(r, len(ps))), b_ub=np.full(r, 2.0), bounds=[(-1, 1)] * len(ps), method='highs'); assert res.status == 0
    y = -res.ineqlin.marginals; resid = {S: Fr(0) for S in ps}; tot = Fr(0); used = []
    for S, io in H.items(): resid[S] += io
    for rr in np.nonzero(y > 1e-9)[0]:
        yr = Fr(float(y[rr])).limit_denominator(64); sg, quad = rows[rr]; tot += yr; used.append((yr, sum(S in H for S in quad)))
        for S, v in zip(quad, (1, -1, 1, -1)): resid[S] -= yr * sg * v
    return -res.fun, 2 * tot + sum(abs(x) for x in resid.values()), used, H
def load_exact(pattern):
    ex = {}
    for f in sorted(glob.glob(pattern)):
        for r in json.load(open(f)): ex[r['n']] = r
    return ex
types = collections.Counter(); yvals = collections.Counter(); nbug = 0
for src, k in (('p408', 4), ('p407', 4), ('p408', 5), ('p407', 5), ('p408', 6)):
    paths = load_list(os.path.join(ML, '%s/out/samples%s_k%d.json' % (src, src[1:], k))); ex = load_exact(os.path.join(ML, '%s/out/exact407_k%d_sh*.json' % (src, k)))
    if src == 'p408' and k == 6: ex.update(load_exact(os.path.join(ML, 'p408/final/exact407_k6_sh*_final.json')))
    gt = collections.Counter(); ge = collections.Counter(); nt = 0; N = 2 * k + 2
    for q, d in enumerate(paths):
        G = parse_g(d['g']); lpv, exb, used, H = lp_full(G)
        for yr, nc in used: types[nc] += 1; yvals[str(yr)] += 1
        if q in ex and ex[q].get('phi') is not None:
            pt = ex[q]['phi']; nt += 1; gap = exb - pt; gt[str(gap) if gap.denominator > 1 else int(gap)] += 1
            if exb < pt: nbug += 1; P('   BUG? %s k%d #%d: certified bound %s < stored Phi_true %d' % (src, k, q, exb, pt))
        if k == 4:
            chi = Chi.from_G(G); s = ''.join('+' if chi.tab[t] > 0 else '-' for t in itertools.combinations(range(N), 3))
            pe = bblib417.exact(N, s, 'X', len(H) if len(H) else 0) if H else 0
            if pe is None: continue
            # exact() scans by 1; X has the parity of U, fine
            g2 = exb - pe; ge[str(g2) if g2.denominator > 1 else int(g2)] += 1
            if exb < pe: nbug += 1; P('   BUG? %s k%d #%d: certified bound %s < exact Phi_edge %d' % (src, k, q, exb, pe))
    P('%s k = %d: %d paths, %d with stored exact Phi_true; histogram of (certified LP bound - Phi_true): %s%s' % (src, k, len(paths), nt, dict(sorted(gt.items(), key=lambda kv: Fr(kv[0]))),
      ('; histogram of (certified LP bound - exact Phi_edge): %s' % dict(sorted(ge.items(), key=lambda kv: Fr(kv[0])))) if k == 4 else ''))
P('certificate rows by number of crossing members among the 4: %s ; multipliers: %s' % (dict(sorted(types.items())), dict(sorted(yvals.items(), key=lambda kv: -kv[1])[:8])))
P('# paths with a certified bound below Phi_true or Phi_edge: %d' % nbug)
