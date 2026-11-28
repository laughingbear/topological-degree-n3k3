"""Exact check of the three certificates, from the definitions only (Python integers / fractions; no SAT, no floats).
For each: closed orientable pseudomanifold, f-vector, a shelling (found and re-verified), neighbourly, all 210 minors
nonzero, n_k at 200 random generic u.   usage: python3 verify_certificates.py"""
import json, itertools, random, glob
from fractions import Fraction as Fr
def det(M):
    M = [[Fr(x) for x in r] for r in M]; n = len(M); d = Fr(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None: return Fr(0)
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n): M[r][c] -= f * M[i][c]
    return d
def orient(F):
    idx = {}
    for a, t in enumerate(F):
        for i in range(4): idx.setdefault(t[:i] + t[i + 1:], []).append((a, i))
    assert all(len(v) == 2 for v in idx.values())
    o = {0: 1}; st = [0]
    while st:
        a = st.pop(); t = F[a]
        for i in range(4):
            for b, j in idx[t[:i] + t[i + 1:]]:
                if b == a: continue
                val = -o[a] * (-1) ** i * (-1) ** j
                if b in o: assert o[b] == val
                else: o[b] = val; st.append(b)
    assert len(o) == len(F)
    return [o[a] for a in range(len(F))]
def faces(f): return {s for r in (1, 2, 3) for s in itertools.combinations(f, r)}
def shell_ok(order):
    """every facet after the first meets the union of the earlier ones in a non-empty union of its triangles
    (all four only for the last facet)"""
    done = faces(order[0])
    for k, f in enumerate(order[1:], 1):
        tr = [t for t in itertools.combinations(f, 3) if t in done]
        if not tr or (len(tr) == 4 and k != len(order) - 1): return False
        gen = set()
        for t in tr: gen |= faces(t) | {t}
        if {s for s in faces(f) if s in done} != {s for s in gen if len(s) < 4}: return False
        done |= faces(f)
    return True
def find_shelling(F):
    import sys; sys.setrecursionlimit(10000)
    def rec(order, rem, done):
        if not rem: return order
        for f in sorted(rem):
            tr = [t for t in itertools.combinations(f, 3) if t in done]
            if not tr or (len(tr) == 4 and len(rem) > 1): continue
            gen = set()
            for t in tr: gen |= faces(t)
            if {s for s in faces(f) if s in done} != gen: continue
            r = rec(order + [f], rem - {f}, done | faces(f))
            if r: return r
        return None
    return rec([F[0]], set(F[1:]), faces(F[0]))
def nk(F, eps, C, u):
    n = [0] * 5
    for G, e in zip(F, eps):
        B = [C[g] for g in G]; D = det(B); k = 0
        for i in range(4):
            di = det(B[:i] + [u] + B[i + 1:]); assert di != 0
            if (di > 0) != (D > 0): k += 1
        n[k] += e * (1 if D > 0 else -1)
    return tuple(n)
random.seed(2026)
for fn in sorted(glob.glob("certificates/*.json")):
    c = json.load(open(fn)); F = [tuple(f) for f in c["facets"]]; C = c["C"]; V = c["V"]
    E = {e for f in F for e in itertools.combinations(f, 2)}; T = {t for f in F for t in itertools.combinations(f, 3)}
    eps = orient(F); assert eps == c["eps"]
    sh = find_shelling(F); assert sh and shell_ok(sh) and sorted(sh) == sorted(F)
    minors = [det([C[i] for i in S]) for S in itertools.combinations(range(V), 4)]; assert all(m != 0 for m in minors)
    seen = set()
    for _ in range(200):
        u = [random.randint(-10 ** 6, 10 ** 6) for _ in range(4)]
        if any(det([C[a], C[b], C[cc], u]) == 0 for a, b, cc in itertools.combinations(range(V), 3)): continue
        seen.add(nk(F, eps, C, u))
    assert len(seen) == 1
    n = seen.pop(); assert list(n) == c["nk"]
    print(f"{fn}: f = ({V}, {len(E)}, {len(T)}, {len(F)}), neighbourly: {len(E) == V * (V - 1) // 2}, shellable: True, "
          f"n_k = {n}, |deg| = {abs(n[0])}, |4 deg + X| = {abs(4 * n[0] + n[1])}, F = {len(F)}")
