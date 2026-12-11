#!/usr/bin/env python3
# Referee check of P324 (Lemma 27.3 / Theorem 27.2), written from the definitions, independent of the package code.
#   - staircase of vertex 0: cells (i,j) = facets {i,i+1,j,j+1}, 1<=i, i+2<=j<=V-2; eps(i,j) = s_F if -C_0 in open cone(C_F) else 0
#   - s_F = sign det(C_i, C_{i+1}, C_j, C_{j+1}) (cyclic order, closing edge (V-1,0) never occurs in the staircase)
#   - deg = sum eps  (checked against Theorem L evaluated at three random u)
#   - Lemma 27.3: the three head cells of every block and the three tail cells (r = 2) sum to {-1,0,1}
#   - Theorem 27.2: |deg| <= U'(V), and the two formulas for U'(V) agree; table values; U(V) identity.
import numpy as np, itertools, sys
rng = np.random.default_rng(20261210)

def facets(V):
    out = []
    for i in range(V):
        for j in range(i+2, V):
            if i == 0 and j == V-1: continue          # edges (0,1) and (V-1,0) share vertex 0
            if (i, j) == (0, V-1): continue
            if j == i+1: continue
            if i == 0 and j+1 == V: continue
            out.append((i, j))
    # (i,j) with edges {i,i+1},{j,j+1} disjoint: j >= i+2 and not (i==0 and j==V-1)
    return [(i, j) for (i, j) in out if not (j+1 == V and i == 0)]

def sgn_det(M):
    return int(np.sign(np.linalg.det(M)))

def in_open_cone(u, M):
    # u = sum lam_m M[m], all lam > 0 ?
    lam = np.linalg.solve(M.T, u)
    return bool(np.all(lam > 1e-9)), float(np.min(np.abs(lam)))

def theoremL_deg(C, u):
    V = len(C); d = 0
    for (i, j) in facets(V):
        M = C[[i, (i+1) % V, j, (j+1) % V]]
        ok, _ = in_open_cone(u, M)
        if ok: d += sgn_det(M)
    return d

def staircase(C):
    V = len(C); eps = {}
    for i in range(1, V-3):
        for j in range(i+2, V-1):
            M = C[[i, i+1, j, j+1]]
            ok, _ = in_open_cone(-C[0], M)
            eps[(i, j)] = sgn_det(M) if ok else 0
    return eps

def Uprime(V):
    B = (V-4)//3; r = (V-4) % 3
    return sum(V-3*t-4 for t in range(B)) + (1 if r >= 1 else 0)

def U(V):
    return (V-4)*(V+1)//6

def U_blocksum(V):
    B = (V-4)//3; r = (V-4) % 3
    return sum(V-3*t-3 for t in range(B)) + r

# 1. formulas
bad = []
for V in range(7, 401):
    B = (V-4)//3; r = (V-4) % 3
    if U_blocksum(V) != U(V): bad.append(('U', V))
    if Uprime(V) != U(V) - B - (1 if r == 2 else 0): bad.append(("U'", V))
print("U(V) block sum == floor((V-4)(V+1)/6) and U'(V) == U - B - [r=2] for V = 7..400:", "OK" if not bad else bad)
tab = [9, 11, 13, 15, 17, 19, 21, 31, 101]
print("V     :", tab)
print("U(V)  :", [U(V) for V in tab])
print("U'(V) :", [Uprime(V) for V in tab])
print("D(V)  :", [((V-3)//2)*((V-3)//2+1)//2 for V in tab])

# 2. random real maps: Theorem L vs staircase, Lemma 27.3 cells, Theorem 27.2
maxabs_head = 0; maxabs_tail = 0; nmaps = 0; worst_ratio = 0.0
for V in range(7, 16):
    for rep in range(40):
        C = rng.standard_normal((V, 4))
        # mild general-position guard
        if min(abs(np.linalg.det(C[list(S)])) for S in itertools.combinations(range(V), 4)) < 1e-6: continue
        eps = staircase(C); d = sum(eps.values())
        for _ in range(3):
            u = rng.standard_normal(4)
            assert theoremL_deg(C, u) == d, ("Theorem L mismatch", V)
        B = (V-4)//3; r = (V-4) % 3
        for t in range(B):
            a = 3*t+1
            head = eps[(a, a+2)] + eps[(a, a+3)] + eps[(a+1, a+3)]
            maxabs_head = max(maxabs_head, abs(head))
            assert abs(head) <= 1, ("Lemma 27.3 head violated", V, t)
        if r == 2:
            tail = eps[(V-5, V-3)] + eps[(V-5, V-2)] + eps[(V-4, V-2)]
            maxabs_tail = max(maxabs_tail, abs(tail))
            assert abs(tail) <= 1, ("Lemma 27.3 tail violated", V)
        assert abs(d) <= Uprime(V), ("Theorem 27.2 violated", V, d)
        worst_ratio = max(worst_ratio, abs(d)/Uprime(V))
        nmaps += 1
print(f"random maps checked: {nmaps} (V = 7..15): Theorem L == staircase at 3 directions each; "
      f"max |head triple| = {maxabs_head}, max |tail triple| = {maxabs_tail}; |deg| <= U'(V) always (max |deg|/U' = {worst_ratio:.3f})")

# 3. Theorem C maps (odd V): deg = D(V) <= U'(V); and the head triples there
for V in range(7, 32, 2):
    t = np.pi*np.arange(V)/V
    C = ((-1.0)**np.arange(V))[:, None]*np.stack([np.cos(t), np.sin(t), np.cos(3*t), np.sin(3*t)], 1)
    eps = staircase(C); d = sum(eps.values()); D = ((V-3)//2)*((V-3)//2+1)//2
    heads = [eps[(3*t_+1, 3*t_+3)]+eps[(3*t_+1, 3*t_+4)]+eps[(3*t_+2, 3*t_+4)] for t_ in range((V-4)//3)]
    assert abs(d) == D and abs(d) <= Uprime(V)
    print(f"Theorem C V={V}: deg={d}, D={D}, U'={Uprime(V)}, U={U(V)}, head triples={heads}")
print("ALL CHECKS PASSED")
