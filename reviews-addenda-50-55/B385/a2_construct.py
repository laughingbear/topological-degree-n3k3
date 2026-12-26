# B385: explicit construction (my repair of the consequence of Lemma 3): honeycomb walk with A = 2 for any R, checked EXACTLY (fractions)
from fractions import Fraction as Fr
from geom import *
import sys
def build(R, eps):
    A = 2; w, A, B, C = honey_walk(A, R); m = A+B+C
    bridges = []
    for (a, b, c) in w:
        if not bridges or bridges[-1] != (b, c): bridges.append((b, c))
    # continue the staircase down to the polygon side (Y_1, Z_C)
    b, c = bridges[-1]
    while b > 1: b -= 1; bridges.append((b, c))
    # |u| values: p_j = |u|(Y_{B-2j}), r_j = |u|(Z_{1+2j}) with p0<r0<r1<p1<p2<r2<r3<p3<...
    # put everything on a common grid of |u| ranks
    rank = {}
    nj = R
    seq = []          # the interleaving, as labels ('Y', j) / ('Z', j)
    for j in range(nj):
        seq += [('Y', j), ('Z', j)] if j % 2 == 0 else [('Z', j), ('Y', j)]
    # insert the odd points Y_{B-2j-1} between Y_{B-2j} and Y_{B-2j-2}, Z_{2+2j} between Z_{1+2j} and Z_{3+2j}: use fractional ranks
    val = {}
    for pos, (g, j) in enumerate(seq): val[(g, 2*j)] = Fr(pos+1)
    def absu(g, k):      # k = 0,1,2,..: Y_{B-k} or Z_{1+k}
        if k % 2 == 0 and (g, k) in val: return val[(g, k)]
        lo = val[(g, k-1)]
        hi = val.get((g, k+1), lo + 2)
        return (lo+hi)/2
    u = {}
    for k in range(B): u[('Y', B-k)] = -absu('Y', k) if (k % 2 == 0 and ('Y', k) in val) else None
    # simpler: fill sequentially
    ys = {}; zs = {}
    for k in range(0, 2*nj, 2): ys[k] = val[('Y', k)]; zs[k] = val[('Z', k)]
    top = max(max(ys.values()), max(zs.values()))
    for k in range(B):
        if k not in ys: ys[k] = (ys[k-1] + ys[k+1])/2 if k+1 in ys else ys[k-1] + 1 + top
    for k in range(C):
        if k not in zs: zs[k] = (zs[k-1] + zs[k+1])/2 if k+1 in zs else zs[k-1] + 1 + top
    scale = Fr(1, 4*(top+B+C+5))
    U = {}; 
    for k in range(B): U[('Y', B-k)] = -ys[k]*scale
    for k in range(C): U[('Z', 1+k)] = zs[k]*scale
    q = {key: (U[key], -U[key]**2) for key in U}          # concave parabola: convex position, rho = -u^2
    def edge(bc): return q[('Y', bc[0])], q[('Z', bc[1])]
    # bends kappa on the diagonals (all bridges except the first and the last, which are polygon sides)
    diags = bridges[1:-1]
    level = Fr(1); alpha = Fr(0); kap = {}
    cross_idx = set(range(4, len(bridges), 4))
    target_hi = True
    for idx, bc in enumerate(bridges):
        if idx == 0 or idx == len(bridges)-1: continue
        (u1, r1), (u2, r2) = edge(bc); dr = r2-r1; du = u2-u1
        if idx in cross_idx and bc in [(x[1], x[2]) for x in w]:
            want = level+1 if target_hi else level-1
            k = (want-alpha)/dr; assert k > 0, (idx, bc, dr, want, alpha)
            target_hi = not target_hi
        else:
            k = Fr(1, 10)/abs(dr) if dr != 0 else Fr(1)
        kap[bc] = k; alpha += k*dr
    def f(pt):
        tot = Fr(0)
        for bc in diags:
            (u1, r1), (u2, r2) = edge(bc)
            lam = (r2-r1)*(pt[0]-u1) - (u2-u1)*(pt[1]-r1)     # positive below the edge (edge goes left to right); gradient (dr, -du)
            if lam > 0: tot += kap[bc]*lam
        return tot
    sig = {key: f(q[key]) for key in q}
    # plane configuration: z_1 = (0,0), z_2 = (eps,0), z_w = y_w (xi_w, 1) on the circle x^2+(y-1)^2 = 1, xi = -u; heights h_w = y_w (sig_w + theta rho_w)
    keys = [('Y', i) for i in range(1, B+1)] + [('Z', i) for i in range(1, C+1)]
    z = [(Fr(0), Fr(0)), (eps, Fr(0))]; s = [Fr(0), -eps*(-level)*(-1)]; d = [Fr(0), Fr(0)]
    # gamma = -gamma_tilde_0 = -level ; h_2 = eps*gamma
    s[1] = eps*(-level)
    for key in keys:
        xi = -q[key][0]; y = 2/(xi*xi+1)
        z.append((y*xi, y)); s.append(y*sig[key]); d.append(y*q[key][1])
    return z, s, d, w, A, B, C
for R in map(int, sys.argv[1:]):
    eps = Fr(1, 10)
    while True:
        z, s, d, w, A, B, C = build(R, eps)
        conv = strictly_convex(z)
        sw = central_sweep(z, s, d, A, A+B)
        seq = [(T[0]+1, T[1]-A+1, T[2]-A-B+1) for _, T in sw]
        tiles = all(sw[i][0][1] == sw[i+1][0][0] for i in range(len(sw)-1))
        ok = conv and seq[:len(w)] == w
        if ok or eps < Fr(1, 10**12): break
        eps /= 10
    print("A=2 R=%d m=%d: eps=%s convex=%s sweep has %d central triangles, intervals tile: %s, sweep begins with the whole honeycomb walk (%d triangles): %s" % (R, len(z), eps, conv, len(seq), tiles, len(w), ok))
    if not ok: print("   sweep", seq, "\n   walk ", w)
