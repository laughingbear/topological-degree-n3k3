# P226 (2026-12-06): fold system on C(V,4) -- one colour class c = (g2 - g1) mod 3 of the generic items as sinks.
# Independent re-implementation of the fold.py conventions as described in the cold-review report:
# chi(t) = var[sorted t] * perm_sign(t); coordinate i of C_v in basis G positive iff chi(G with g_i -> v) * chi(G) > 0;
# s_G = eps_G * chi(G); M_4(v) = sum of s_G over facets G (v not in G) with all four coordinates negative.
# Run: python p226_cyclic_colouring.py   (seconds)
import itertools, collections
import numpy as np

def perm_sign(t):
    t = list(t); s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
    return s

def cyclic_facets(V):
    F = set()
    for i in range(V):
        for j in range(V):
            S = {i, (i + 1) % V, j, (j + 1) % V}
            if len(S) == 4: F.add(tuple(sorted(S)))
    return sorted(F)

def orient(F):
    tri = collections.defaultdict(list)
    for f in F:
        for i in range(4): tri[f[:i] + f[i + 1:]].append((f, i))
    o = {F[0]: 1}; stack = [F[0]]
    while stack:
        a = stack.pop()
        for i in range(4):
            for (b, j) in tri[a[:i] + a[i + 1:]]:
                if b == a: continue
                val = -o[a] * (-1) ** i * (-1) ** j
                if b in o: assert o[b] == val
                else: o[b] = val; stack.append(b)
    assert len(o) == len(F)
    return o

def M4_all(V, F, eps, chi):
    out = []
    for v in range(V):
        tot = 0
        for G in F:
            if v in G: continue
            cg = chi(G)
            if all(chi(G[:i] + (v,) + G[i + 1:]) * cg < 0 for i in range(4)):
                tot += eps[G] * cg
        out.append(tot)
    return out

def gaps(V, G, v):
    S = set(G); seq = [(v + t) % V for t in range(1, V)]
    idx = [t for t, x in enumerate(seq) if x in S]
    p0, q0 = idx[0], idx[2]
    if not (idx[1] == p0 + 1 and idx[3] == q0 + 1): return None
    return (q0 - (p0 + 2), (V - 1) - (q0 + 2), p0)   # (g1, g2, g3)

def build(V, k):
    F = cyclic_facets(V); eps = orient(F); Fset = set(F)
    var = {G: eps[G] for G in F}                      # same-sign: s_G = +1
    req = {}; conflicts = 0; nsel = collections.Counter()
    for v in range(V):
        for G in F:
            if v in G: continue
            g = gaps(V, G, v)
            if g is None or min(g) < 1 or (g[1] - g[0]) % 3 != k: continue
            nsel[v] += 1
            for i in range(4):
                H = G[:i] + (v,) + G[i + 1:]; s = tuple(sorted(H))
                val = -var[G] * perm_sign(H)          # chi(H) = -chi(G)
                if s in Fset:
                    conflicts += var[s] != val; continue
                if s in req and req[s] != val: conflicts += 1
                req[s] = val
    def rot(s):
        t = tuple((x + 1) % V for x in s); return tuple(sorted(t)), perm_sign(t)
    lams = {var[rot(G)[0]] * var[G] * rot(G)[1] for G in F}
    assert len(lams) == 1; lam = lams.pop()
    full = dict(var); full.update(req); orbit_bad = 0
    for s in itertools.combinations(range(V), 4):     # rotation-equivariant fill of the rest
        if s in full: continue
        val = 1; cur = s; orb = []
        while True:
            orb.append((cur, val)); nxt, ps = rot(cur); nval = lam * val * ps
            if nxt == s: orbit_bad += nval != 1; break
            cur, val = nxt, nval
        for c, vv in orb: full[c] = vv
    chi = lambda t: full[tuple(sorted(t))] * perm_sign(t)
    m = M4_all(V, F, eps, chi)
    return dict(V=V, k=k, sel_per_v=sorted(set(nsel.values())), conflicts=conflicts,
                orbit_bad=orbit_bad, M4=sorted(set(m)), cap=V * (V - 3) // 8)

if __name__ == "__main__":
    rng = np.random.default_rng(1); V = 10; F = cyclic_facets(V); eps = orient(F); bad = 0
    for _ in range(60):
        C = rng.standard_normal((V, 4))
        bad += len(set(M4_all(V, F, eps, lambda t: int(np.sign(np.linalg.det(C[list(t)])))))) != 1
    print("real-map sanity (C(10,4), 60 Gaussian maps): unequal M4 in", bad)
    for V in (39, 40, 41):
        for k in range(3): print(build(V, k))
