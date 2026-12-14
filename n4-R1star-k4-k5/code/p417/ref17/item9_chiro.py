"""Item 9 (OWN, optional): chirotope-level kill test of (E_H).
Phi_H depends only on the chirotope (positive 4-sets, iota, cells).  Random walk / hill climb over uniform rank-3 chirotopes on
N = 2k + 2 labels, realisable or not:
  moves: (i) mutation = flip chi on one triple, kept only if every 3-term Grassmann-Pluecker relation through that triple still
         holds (for uniform rank 3 the 3-term relations characterise chirotopes);  (ii) reorientation of one element.
  score: (Phi_H - k^2, U); moves with score >= current are accepted; restarts from real configurations.
Any Phi_H > k^2 is re-verified from scratch (full GP check of the chirotope, phiH.c witness checked in Python) and, at N >= 9,
tested for realisability by a numerical search for vectors with the given signs (a found realisation is re-checked exactly).
usage: python3 item9_chiro.py RUN_DIR LOG k seconds seed"""
import sys, os, json, random, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core17 import *
import numpy as np
RUN, LOGP, k, wall, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
out = open(LOGP, 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
N = 2 * k + 2; rng = random.Random(seed)
TR = list(itertools.combinations(range(N), 3)); TI = {t: q for q, t in enumerate(TR)}
def tri(a, b, c):
    t = [a, b, c]; s = 1
    for i in range(3):
        for j in range(2 - i):
            if t[j] > t[j + 1]: t[j], t[j + 1] = t[j + 1], t[j]; s = -s
    return TI[tuple(t)], s
REL = []                    # each relation: three terms, each a pair of (index, parity) and a term sign
for x in range(N):
    oth = [y for y in range(N) if y != x]
    for y1, y2, y3, y4 in itertools.combinations(oth, 4):
        REL.append(((tri(x, y1, y2), tri(x, y3, y4), 1), (tri(x, y1, y3), tri(x, y2, y4), -1), (tri(x, y1, y4), tri(x, y2, y3), 1)))
BYT = [[] for _ in TR]
for r, rel in enumerate(REL):
    for (p, q, s) in rel:
        BYT[p[0]].append(r); BYT[q[0]].append(r)
def rel_ok(chi, r):
    vals = set()
    for (p, q, s) in REL[r]:
        vals.add(s * p[1] * chi[p[0]] * q[1] * chi[q[0]])
    return len(vals) == 2
def full_ok(chi): return all(rel_ok(chi, r) for r in range(len(REL)))
def to_Chi(chi): return Chi(N, {t: int(chi[q]) for q, t in enumerate(TR)})
def phiH_of(chi):
    C = to_Chi(chi); H, _ = crossing(C); cells = H_cells(C, H)
    v, eta, _ = phiH_exact(H, cells)
    return v, len(H), H, cells
def from_G(G): C = Chi.from_G(G); return [C.tab[t] for t in TR]

def realise_numeric(chi, tries=200):
    """search vectors with the given triple signs: minimise hinge loss of -chi*det + margin; exact recheck"""
    sg = np.array(chi, dtype=float); idx = np.array(TR)
    for t in range(tries):
        X = np.random.default_rng(seed * 1000 + t).normal(size=(N, 3))
        for it in range(3000):
            A = X[idx[:, 0]]; B = X[idx[:, 1]]; Cc = X[idx[:, 2]]
            d = np.einsum('ij,ij->i', A, np.cross(B, Cc)); viol = sg * d < 0.05
            if not viol.any():
                G = [tuple(Fr(float(z)) for z in r) for r in X]
                if from_G(G) == list(chi): return G
                break
            gA = np.cross(B, Cc); gB = np.cross(Cc, A); gC = np.cross(A, B)
            grad = np.zeros_like(X); w = (sg * viol)[:, None]
            np.add.at(grad, idx[:, 0], w * gA); np.add.at(grad, idx[:, 1], w * gB); np.add.at(grad, idx[:, 2], w * gC)
            X += 0.05 * grad; X /= np.linalg.norm(X, axis=1)[:, None]
    return None

starts = []
if k == 3:
    starts.append(('thmC3', from_G(thmC_G(3))))
    for q in range(30): starts.append(('rand8_%d' % q, from_G(random_G(8, rng))))
if k == 4:
    starts.append(('thmC4', from_G(thmC_G(4))))
    d = json.load(open(os.path.join(RUN, 'p412/out/famH412_climbfrom_p408k4_s4161.json')))[6]; starts.append(('eq_s4161', from_G(parse_g(d['g']))))
    for src in ('p408', 'p407'):
        for q, dd in enumerate(load_list(os.path.join(RUN, '%s/out/samples%s_k4.json' % (src, src[1:])))):
            starts.append(('%s_%d' % (src, q), from_G(parse_g(dd['g']))))
    rng.shuffle(starts)
P('# chirotope walk: k %d N %d, %d triples, %d GP relations, %d starts, wall %.0f s, seed %d' % (k, N, len(TR), len(REL), len(starts), wall, seed))
t0 = time.time(); evals = 0; nmut = nreo = 0; best = None; seen_noreal = 0; restart = 0; hist = {}
while time.time() - t0 < wall:
    name, chi = starts[restart % len(starts)]; chi = list(chi); restart += 1
    assert full_ok(chi)
    v, U, H, cells = phiH_of(chi); cur = (v - k * k, U); stale = 0
    while time.time() - t0 < wall and stale < 600:
        c2 = list(chi)
        if rng.random() < 0.15:
            e = rng.randrange(N)
            for q, t in enumerate(TR):
                if e in t: c2[q] = -c2[q]
            kind = 'reo'
        else:
            q = rng.randrange(len(TR)); c2[q] = -c2[q]
            if not all(rel_ok(c2, r) for r in BYT[q]): stale += 1; continue
            kind = 'mut'
        v2, U2, H2, cells2 = phiH_of(c2); evals += 1
        sc = (v2 - k * k, U2); hist[sc[0]] = hist.get(sc[0], 0) + 1
        if sc >= cur:
            stale = 0 if sc > cur else stale + 1
            chi, cur = c2, sc
            if kind == 'mut': nmut += 1
            else: nreo += 1
        else: stale += 1
        if cur[0] > 0:
            assert full_ok(chi)
            v3, U3, H3, cells3 = phiH_of(chi)
            P('!!! Phi_H = %d > k^2 = %d (U %d) on a chirotope; full GP check passed; chi = %s' % (v3, k * k, U3, ''.join('+' if x > 0 else '-' for x in chi)))
            G = realise_numeric(chi) if N >= 9 else 'N <= 8: every uniform rank-3 chirotope is realisable (Goodman-Pollack)'
            P('    realisation: %s' % (G if isinstance(G, str) else ('FOUND (exactly rechecked)' if G else 'not found by the numerical search')))
            break
    if best is None or cur > best[0]: best = (cur, name, ''.join('+' if x > 0 else '-' for x in chi))
    if restart % 10 == 0:
        P('restart %d (%s): end score %s | evals %d, accepted mutations %d, reorientations %d, %.0f s | best so far %s'
          % (restart, name, cur, evals, nmut, nreo, time.time() - t0, best[0]))
P('# done: %d restarts, %d evaluations, accepted moves %d mutations + %d reorientations; histogram of Phi_H - k^2 over evaluated chirotopes %s; best %s from %s'
  % (restart, evals, nmut, nreo, dict(sorted(hist.items())), best[0], best[1]))
P('# best chirotope (triples in lex order): %s' % best[2])
