# Recompute the certificate of data/CERT-degree7-edges.md from the coordinates, exact integers, own code.
import re, ast, geo, comb
from itertools import combinations
txt = open('../data/CERT-degree7-edges.md').read()
blocks = re.split(r'## Example \d+:', txt)[1:]
vecs = re.findall(r'vectors (\{.*\})', txt)
hits = re.findall(r'hit (\d+) K (\d+) edge \((\d+), (\d+)\)', txt)
def run(block, vec, hit):
    pts = []
    for ln in block.splitlines():
        m = re.match(r'(\d+): \[(.*)\]$', ln.strip())
        if m: pts.append([int(t) for t in m.group(2).split(',')])
    V = len(pts); P = pts
    assert all(p[4] > 0 for p in P) and len(set(p[4] for p in P)) == 1
    C = {int(k): v for k, v in ast.literal_eval(vec).items()}
    e = (int(hit[2]), int(hit[3])); K = int(hit[1])
    chi = geo.chirotope(P); F = geo.facets(chi, V); r = comb.analyse(F, V)
    print('V', V, 'facets', len(F), 'edges', r['E'], 'of', V*(V-1)//2, 'missing', V*(V-1)//2 - r['E'], 'F = E - V ?', len(F) == r['E'] - V)
    deg = r['deg'][e]; link = set()
    for f in F:
        if set(e) <= set(f): link |= set(f) - set(e)
    print('edge', e, 'degree', deg, '(claimed', K, ') link', sorted(link))
    N = set(C); print('vector corners', sorted(N), '= edge + link:', N == set(e) | link)
    # degree histogram
    from collections import Counter
    print('degree histogram', sorted(Counter(r['deg'].values()).items()))
    def chi5(S): return chi[tuple(sorted(S))]
    def d4(T):
        d = geo.det([C[i] + [0] for i in T][:0] or [C[i] for i in T])
        return geo.sgn(d)
    zero4 = [T for T in combinations(sorted(N), 4) if geo.det([C[i] for i in T]) == 0]
    print('4-sets of vectors with det 0:', len(zero4))
    def lam(S):
        S = sorted(S); cs = chi5(S); out = []
        for k in range(5):
            rest = S[:k] + S[k+1:]
            out.append((-1)**k * cs * geo.sgn(geo.det([C[i] for i in rest])))
        return S, out
    fail = []
    # (a) surface tetrahedra inside the 9 corners positive, for every inner corner z (all corners of the shape)
    na = 0
    for t in F:
        if not set(t) <= N: continue
        na += 1; vals = set()
        for z in range(V):
            if z in t: continue
            S = sorted(list(t) + [z]); k = S.index(z)
            cs = chi5(S); vals.add((-1)**k * cs * geo.sgn(geo.det([C[i] for i in t])))
        if vals != {1}: fail.append(('surface', t, vals))
    # sides of every 4-set of the 9 corners
    nb = 0; nc = 0; lev = Counter()
    for T in combinations(sorted(N), 4):
        side = {1: [], -1: []}
        for p in range(V):
            if p in T: continue
            side[chi5(list(T) + [p]) * geo.perm_sign(list(T) + [p]) if hasattr(geo, 'perm_sign') else None].append(p)
        for s in (1, -1):
            B = side[s]
            if len(B) == 1 and B[0] in N:
                w = B[0]; S, L = lam(list(T) + [w]); kw = S.index(w); npos = sum(1 for x in L if x > 0)
                nb += 1
                ok = (npos == 5) or (npos == 1 and L[kw] < 0)
                lev['level1 pattern %s' % ('5' if npos == 5 else ('1' if ok else 'BAD %d' % npos))] += 1
                if not ok: fail.append(('hole pair', T, w, L))
            if 1 <= len(B) <= 3 and set(B) <= N:
                for w in B:
                    S, L = lam(list(T) + [w]); nc += 1
                    lev['level %d' % len(B)] += 1
                    if sum(1 for x in L if x > 0) % 2 == 0: fail.append(('product rule', T, w, len(B), L))
    print('surface tetrahedra checked', na, '; level-1 hole pairs', nb, '; product-rule 5-sets', nc, dict(lev))
    print('FAILURES', len(fail), fail[:5])
    return fail
# add perm_sign to geo namespace
from om import perm_sign; geo.perm_sign = perm_sign
for blk, vec, hit in zip(blocks, vecs, hits):
    print('=====', blk.splitlines()[0].strip()); run(blk, vec, hit)
print('---- missing edges among / at the 9 corners')
for blk, vec, hit in zip(blocks, vecs, hits):
    pts = [[int(t) for t in m.group(2).split(',')] for m in (re.match(r'(\d+): \[(.*)\]$', l.strip()) for l in blk.splitlines()) if m]
    V = len(pts); chi = geo.chirotope(pts); F = geo.facets(chi, V); r = comb.analyse(F, V)
    N = set(int(k) for k in ast.literal_eval(vec))
    miss = [e for e in combinations(range(V), 2) if e not in r['deg']]
    print('V', V, 'missing', miss, '; among the 9:', [e for e in miss if set(e) <= N], '; touching the 9:', len([e for e in miss if set(e) & N]))
