"""Rule 2: definitions. u-independence, M4(v) at every vertex, orientation comparability (via linking number
with ONE fixed orientation of S^3, for V, V-1, V-2), cyclic-order sign rule (claim 7 sign statement)."""
import sys, random
sys.path.insert(0, '/home/claude/referee')
from ref_core import *

rng = random.Random(20261128)
sig_seen = set()
rule_seen = set()
nmaps = 0
for V in (7, 8, 9, 10, 11, 12):
    for trial in range(40 if V <= 10 else 15):
        C = rand_map(V, 30, rng)
        nmaps += 1
        allv = tuple(range(V))
        ds = set()
        for _ in range(6):
            u = tuple(rng.randint(-10**6, 10**6) for _ in range(4))
            ds.add(deg_u(C, V, allv, u))
        ms = {M4(C, V, allv, v) for v in range(V)}
        assert len(ds) == 1 and ms == ds, (V, ds, ms)
        d = ds.pop()
        # linking number, fixed convention, full polygon
        L = lk_anti(C, list(range(V)), [list(range(V))])
        assert L % 2 == 0
        if L != 0:
            sig_seen.add(('full', sgn(d) * sgn(L)))
        assert abs(2 * d) == abs(L)
        # removed polytopes: one and two vertices (all singles, all pairs for small V, random pairs else)
        sets = [(j,) for j in range(V)] + [(j, (j + 1) % V) for j in range(V)]
        allpairs = [(j, k) for j in range(V) for k in range(j + 1, V)]
        sets += rng.sample(allpairs, min(len(allpairs), 12))
        for S in sets:
            verts = tuple(i for i in range(V) if i not in S)
            ms = {M4(C, V, verts, v) for v in verts}
            u = tuple(rng.randint(-10**6, 10**6) for _ in range(4))
            ms.add(deg_u(C, V, verts, u))
            assert len(ms) == 1, (V, S, ms)
            dS = ms.pop()
            LS = lk_anti(C, list(verts), [list(verts)])
            assert abs(LS) == abs(2 * dS)
            if LS != 0:
                sig_seen.add(('minus%d' % len(S), sgn(dS) * sgn(LS)))
        # sign rule: eps_G * (sorted det sign) == sigma * sign det(C_i,C_i+1,C_k,C_k+1) (edges in cyclic order)
        for verts in [allv, tuple(i for i in range(V) if i != 3), tuple(i for i in range(V) if i not in (0, 1)),
                      tuple(i for i in range(V) if i not in (V - 1, 0)), tuple(i for i in range(V) if i not in (2, 6))]:
            n = len(verts)
            tab = eps_table(V, verts)
            for a in range(n):
                for b in range(a + 1, n):
                    if {a, (a + 1) % n} & {b, (b + 1) % n}:
                        continue
                    G = tuple(sorted({verts[a], verts[(a + 1) % n], verts[b], verts[(b + 1) % n]}))
                    sG = tab[G] * sgn(det4(*(C[g] for g in G)))
                    cyc = sgn(det4(C[verts[a]], C[verts[(a + 1) % n]], C[verts[b]], C[verts[(b + 1) % n]]))
                    rule_seen.add(sG * cyc)
print("maps tested:", nmaps)
print("sign(deg)/sign(lk(A Gamma,Gamma)) values seen (polytope kind, sign):", sorted(sig_seen))
print("s_G / sign det(C_i,C_i+1,C_k,C_k+1) values seen:", sorted(rule_seen))
