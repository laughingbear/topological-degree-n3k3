"""P360 independent checker (generalised from p359/check_cert9.py) for F* certificate files at any N: python3 check_cert.py N bound file.json [...]
Relations must lie on faces whose complement is a WINDOW (6 consecutive labels) or an END BLOCK ({0,1,2} or {N-3,N-2,N-1} against a corner triangle at gap >= 5), length 4.
Original docstring: independent checker for p358/out/certificates_V9_U10.json.  Uses NO project library (no fliplib / loclib / f9lib / linlib).
V = 9: N = 8 labels, labelled simplicial 3-spheres (facets = 4-sets as bitmasks), H-facets F = [8] minus {i-1,i,j-1,j}, 1 <= i, i+2 <= j <= 7.
For each certificate:
 (1) facets form a closed orientable pseudomanifold (every triangle in exactly 2 facets, consistent orientation found by BFS);
 (2) iota_F = orientation sign of F in sorted label order (global sign fixed by the first facet; the bound is symmetric under eta -> -eta);
 (3) every relation q (list of facet indices, sign s, weight mu) lies on ONE edge cycle: all facets of q contain a common edge E whose
     complement T is a window {a-1..a+4}... i.e. two disjoint corner triangles {a-1,a,a+1} u {b-1,b,b+1}, 1 <= a, a+3 <= b <= 6, and q is a
     cyclically ordered subsequence (up to rotation and reflection) of the facets around E in their cyclic order (consecutive share a triangle);
     q has length 4 or 6, mu > 0;
 (4) exact identity with fractions: residual r = iota*1_H - sum mu s a_q;  cost = 2 sum mu + sum |r|  <=  8 and cost equals the stored cost;
 (5) Fact check by brute force: for every cyclic +-1 sequence of length m <= 8 with <= 2 changes, |a_q| <= 2 for every even cyclically ordered q.
Coverage: every labelled complex with U >= 10 obtained by labelling a sphere of the REFEREE's independent enumeration
(referee-batch5/out/spheres_own.json, 47 spheres) appears among the certificates (as a facet set)."""
import json, os, itertools, collections, time
from fractions import Fraction as Fr
import numpy as np, sys
H_ = os.path.dirname(os.path.abspath(__file__)); N = int(sys.argv[1]); BOUND = Fr(sys.argv[2]); FILES = sys.argv[3:]; ALL = (1 << N) - 1
HSET = set()
for i in range(1, N):
    for j in range(i + 2, N): HSET.add(ALL ^ ((1 << (i - 1)) | (1 << i) | (1 << (j - 1)) | (1 << j)))
def bl(x): return [v for v in range(N) if x >> v & 1]
TRI_T = set()
for a in range(1, N - 1):
    for b in range(a + 3, N - 1):
        if b == a + 3 or ((a == 1 or b == N - 2) and b - a >= 5): TRI_T.add(sum(1 << v for v in (a - 1, a, a + 1, b - 1, b, b + 1)))
WINDOWS = {sum(1 << v for v in range(a, a + 6)) for a in range(N - 5)}
# (5) the Fact
def alt(seq): return sum((-1) ** s * x for s, x in enumerate(seq))
fact_ok = True
for m in range(2, 9):
    for eta in itertools.product((1, -1), repeat=m):
        if sum(eta[t] != eta[(t + 1) % m] for t in range(m)) > 2: continue
        for r in (4, 6, 8):
            for sub in itertools.combinations(range(m), r):
                if abs(alt([eta[s] for s in sub])) > 2: fact_ok = False
print('(5) Fact |a_q| <= 2 for every admissible +-1 cyclic sequence (m <= 8):', fact_ok)
def orient(fl):
    ridges = collections.defaultdict(list)
    for t, F in enumerate(fl):
        for v in bl(F): ridges[F ^ (1 << v)].append(t)
    if any(len(x) != 2 for x in ridges.values()): return None, ridges
    sig = [0] * len(fl); sig[0] = 1; st = [0]
    while st:
        t = st.pop(); F = fl[t]; pf = bl(F)
        for p, v in enumerate(pf):
            R = F ^ (1 << v); u = [x for x in ridges[R] if x != t][0]; w = bl(fl[u] ^ R)[0]; pu = bl(fl[u]).index(w)
            s = -sig[t] * (-1) ** (p + pu)
            if sig[u] == 0: sig[u] = s; st.append(u)
            elif sig[u] != s: return None, ridges
    return sig, ridges
def edge_cycle(fl, ridges, E):
    around = [t for t, F in enumerate(fl) if F & E == E]
    order = [around[0]]; prev = None; cur = around[0]
    while True:
        nxt = None
        for v in bl(fl[cur] ^ E):
            R = fl[cur] ^ (1 << v)
            u = [x for x in ridges[R] if x != cur][0]
            if u != prev and (len(order) < 2 or u != order[-2]): nxt = u; break
        if nxt == order[0] or nxt is None: break
        order.append(nxt); prev, cur = cur, nxt
    return order, around
def is_cyc_subseq(q, cyc):
    m = len(cyc); pos = {t: p for p, t in enumerate(cyc)}
    if any(t not in pos for t in q) or len(set(q)) != len(q): return False
    for seq in (q, q[::-1]):
        ps = [pos[t] for t in seq]
        # cyclically increasing: exactly one descent (or zero) when read cyclically
        desc = sum(ps[s] > ps[(s + 1) % len(ps)] for s in range(len(ps)))
        if desc == 1: return True
    return False
cert = [C for f in FILES for C in json.load(open(f))]
t0 = time.time(); bad = collections.Counter(); maxcost = Fr(0); kinds = collections.Counter(); stored = set()
for C in cert:
    fl = list(C['facets']); stored.add(frozenset(fl))
    if sorted(fl) != fl or len(set(fl)) != len(fl) or any(bin(F).count('1') != N - 4 or F > ALL for F in fl): bad['facet format'] += 1; continue
    sig, ridges = orient(fl)
    if sig is None: bad['not orientable pseudomanifold'] += 1; continue
    U = sum(F in HSET for F in fl)
    if U != C['U']: bad['U'] += 1
    res = [Fr(sig[t]) if fl[t] in HSET else Fr(0) for t in range(len(fl))]; cost = Fr(0)
    cycles = {}
    for rel in C['relations']:
        q, s, mu = (rel['q'], rel['s'], rel['mu']) if isinstance(rel, dict) else rel
        mu = Fr(mu)
        if mu <= 0 or s not in (1, -1) or len(q) != 4: bad['relation format'] += 1; continue
        E = fl[q[0]]
        for t in q: E &= fl[t]
        if bin(E).count('1') != N - 6: bad['no common face with N-6 labels'] += 1; continue
        T = ALL ^ E
        if T not in TRI_T: bad['face complement not a window or end block (gap >= 5)'] += 1; continue
        if E not in cycles: cycles[E] = edge_cycle(fl, ridges, E)
        cyc, around = cycles[E]
        if sorted(cyc) != sorted(around): bad['edge link not a single cycle'] += 1; continue
        if not is_cyc_subseq(list(q), cyc): bad['q not a cyclic subsequence'] += 1; continue
        kinds[('window' if T in WINDOWS else 'end block', len(q))] += 1
        cost += 2 * mu
        for p, t in enumerate(q): res[t] -= mu * s * (-1) ** p
    cost += sum(abs(x) for x in res)
    if cost != Fr(C['cost']): bad['cost differs from stored'] += 1
    if cost > BOUND: bad['cost > bound'] += 1
    if C['U'] <= (N // 2 - 1) ** 2: bad['U not above k^2'] += 1
    maxcost = max(maxcost, cost)
print('N', N, 'bound', BOUND, 'certificates', len(cert), 'distinct complexes', len(stored), 'problems', dict(bad), 'max exact cost', maxcost, 'relations used', dict(kinds), round(time.time() - t0, 1), 's')
