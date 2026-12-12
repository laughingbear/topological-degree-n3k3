"""P357 main: straight-line moves g(t) = (1-t) gA + t gB from a random path gA to an extremal path gB (Theorem C, randomly
rotated in R^3; positive rescaling is irrelevant).  Exact mutation times = roots of the 3x3 dets (cubics).  In every interval between
mutations Phi_LP is sampled at fractions 0.2, 0.5, 0.8 (and the chirotope is checked constant there).
Records per segment: intervals, Phi samples, off-mutation changes (Phi differs inside one interval), the jump at each mutation and
its triple, and whether Phi is monotone along the segment.  Usage: mutwalk.py V seed seconds [target: thmC|tail<t>]"""
import sys, os, json, time, itertools, collections, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from mutlib import thmC, table, phi_lp, unit, triple_roots, chirotope
sys.path.insert(0, os.path.join(H, '..', 'p356')); from fliplib import Setting
FS = Setting(int(sys.argv[1]) - 1)
def phi_face(g):
    """Phi_face of the Gale polytope of g: facets = complements of 4-sets whose dependence has one sign (D1)."""
    N = len(g); fac = set()
    for S in itertools.combinations(range(N), 4):
        a, b, c, d = (g[x] for x in S)
        dep = np.sign([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])])
        if (dep == dep[0]).all(): fac.add(FS.ALL ^ sum(1 << x for x in S))
    return FS.phi_face(FS.analyse(fac)) if fac else 0          # no facets: 0 not in conv(g), no crossings, Phi = 0
V, seed, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); tgt = sys.argv[4] if len(sys.argv) > 4 else 'thmC'
N = V - 1; rng = np.random.default_rng(seed); g0 = thmC(V)
if tgt.startswith('tail'):
    t_ = int(tgt[4:]); order = list(range(N - t_)) + list(range(N - 1, N - t_ - 1, -1)); gt = np.zeros_like(g0)
    for l in range(N): gt[order[l]] = g0[l]
    g0 = gt
def rand_rot():
    Q, R = np.linalg.qr(rng.standard_normal((3, 3))); Q = Q * np.sign(np.diag(R))
    return Q if np.linalg.det(Q) > 0 else -Q
segs = []; t0 = time.time()
while time.time() - t0 < secs:
    gA = unit(rng.standard_normal((N, 3))); gB = g0 @ rand_rot().T
    roots = triple_roots(gA, gB); cuts = [0.] + [r for r, _ in roots] + [1.]
    ivs = []
    for a in range(len(cuts) - 1):
        lo, hi = cuts[a], cuts[a + 1]
        if hi - lo < 1e-9: continue
        fr = (0.2, 0.5, 0.8) if hi - lo > 1e-6 else (0.5,)
        gs = [(1 - (lo + f * (hi - lo))) * gA + (lo + f * (hi - lo)) * gB for f in fr]
        chi = {chirotope(x) for x in gs}
        ph = [phi_lp(x) for x in gs]; U = [len(table(x)) for x in gs]
        ivs.append(dict(lo=lo, hi=hi, phi=ph, U=U, chi_const=len(chi) == 1, face=phi_face(gs[len(gs) // 2])))
    ev = []
    for a in range(1, len(ivs)):
        tr = [list(tr) for r, tr in roots if ivs[a - 1]['hi'] - 1e-12 <= r <= ivs[a]['lo'] + 1e-12]
        ev.append(dict(t=ivs[a]['lo'], triples=tr, dphi=ivs[a]['phi'][0] - ivs[a - 1]['phi'][-1], dU=ivs[a]['U'][0] - ivs[a - 1]['U'][-1], dface=ivs[a]['face'] - ivs[a - 1]['face']))
    seq = [p for iv in ivs for p in iv['phi']]
    segs.append(dict(gA=gA.tolist(), gB=gB.tolist(), n_mut=len(roots), intervals=ivs, events=ev,
                     off_mut=sum(len(set(iv['phi'])) > 1 for iv in ivs), chi_bad=sum(not iv['chi_const'] for iv in ivs),
                     monotone=all(b >= a for a, b in zip(seq, seq[1:])), drops=sum(b < a for a, b in zip(seq, seq[1:])),
                     phi_start=seq[0], phi_end=seq[-1], face_monotone=all(ivs[a]['face'] >= ivs[a - 1]['face'] for a in range(1, len(ivs))),
                     face_below_lp=sum(iv['face'] < max(iv['phi']) for iv in ivs), face_max=max(iv['face'] for iv in ivs)))
tag = f'V{V}_{tgt}_s{seed}'
json.dump(segs, open(os.path.join(H, 'out', tag + '.json'), 'w'))
jumps = collections.Counter(e['dphi'] for s in segs for e in s['events'])
print(tag, 'segments', len(segs), 'mutations', sum(s['n_mut'] for s in segs), 'intervals', sum(len(s['intervals']) for s in segs),
      '| off-mutation Phi changes', sum(s['off_mut'] for s in segs), 'chirotope not constant in interval', sum(s['chi_bad'] for s in segs),
      '| monotone segments', sum(s['monotone'] for s in segs), '| jump sizes at mutations', dict(sorted(jumps.items())),
      '| end Phi', collections.Counter(s['phi_end'] for s in segs), '| Phi_face jumps', dict(sorted(collections.Counter(e['dface'] for s in segs for e in s['events']).items())),
      'face-monotone segments', sum(s['face_monotone'] for s in segs), 'Phi_face < Phi_LP intervals', sum(s['face_below_lp'] for s in segs), 'max Phi_face', max(s['face_max'] for s in segs), flush=True)
