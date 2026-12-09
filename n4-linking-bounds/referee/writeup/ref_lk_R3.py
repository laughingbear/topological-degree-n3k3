#!/usr/bin/env python3
# ref_lk_R3.py -- write-up referee: recount the linking numbers of referee/c6_break_R3_n6.json with own code, two ways in R^3:
#  (a) signed crossings between the two components in a random generic projection, halved;
#  (b) signed intersections of the edges of B with the fan of triangles (A_0, A_i, A_{i+1}) of A (a 2-chain bounded by A).
# Also: the S^3 vectors stored with them, lk(A, -B') by the join degree at random points (own code, README Prop. 25.5 formula).
import sys, json, itertools, numpy as np
W = json.load(open(sys.argv[1])); rng = np.random.default_rng(2025)
def lk_proj(A, B, seed):
    r = np.random.default_rng(seed); Q, _ = np.linalg.qr(r.standard_normal((3, 3))); A = A @ Q; B = B @ Q; tot = 0
    for i in range(len(A)):
        p, p2 = A[i], A[(i + 1) % len(A)]
        for j in range(len(B)):
            q, q2 = B[j], B[(j + 1) % len(B)]
            d1, d2 = p2 - p, q2 - q
            M = np.array([[d1[0], -d2[0]], [d1[1], -d2[1]]])
            if abs(np.linalg.det(M)) < 1e-12: continue
            s, u = np.linalg.solve(M, (q - p)[:2])
            if 0 < s < 1 and 0 < u < 1:
                zA = p[2] + s * d1[2]; zB = q[2] + u * d2[2]
                # crossing sign: with over strand o and under strand w, sign = sign of (o x w)_z
                over, under = (d1, d2) if zA > zB else (d2, d1)
                tot += int(np.sign(over[0] * under[1] - over[1] * under[0]))
    assert tot % 2 == 0; return tot // 2
def lk_fan(A, B):
    tot = 0
    for i in range(1, len(A) - 1):
        T = (A[0], A[i], A[i + 1]); nrm = np.cross(T[1] - T[0], T[2] - T[0])
        for j in range(len(B)):
            q, q2 = B[j], B[(j + 1) % len(B)]; h1, h2 = np.dot(q - T[0], nrm), np.dot(q2 - T[0], nrm)
            if h1 * h2 >= 0: continue
            x = q + (q2 - q) * (h1 / (h1 - h2))                       # point of the segment in the plane of T
            # barycentric test
            M = np.array([T[1] - T[0], T[2] - T[0]]).T; lam = np.linalg.lstsq(M, x - T[0], rcond=None)[0]
            if lam[0] > 0 and lam[1] > 0 and lam[0] + lam[1] < 1: tot += 1 if h2 > h1 else -1
    return tot
def joindeg(A, B, p):
    tot = 0
    for i in range(len(A)):
        for q in range(len(B)):
            T = np.array([A[i], A[(i + 1) % len(A)], B[q], B[(q + 1) % len(B)]])
            if np.all(np.linalg.solve(T.T, p) > 0): tot += int(np.sign(np.linalg.det(T)))
    return tot
for m in sorted(W, key=int):
    A, B = np.array(W[m]['A_R3']), np.array(W[m]['B_R3'])
    proj = [lk_proj(A, B, s) for s in range(5)]; fan = lk_fan(A, B); fanBA = lk_fan(B, A)
    A4, B4 = np.array(W[m]['A']), np.array(W[m]['Bprime'])
    jd = [joindeg(A4, -B4, rng.standard_normal(4)) for _ in range(3)]
    # R^3 -> S^3 consistency: central projection x -> (x, 1)/|.|
    A3 = np.c_[A, np.ones(len(A))]; B3 = np.c_[B, np.ones(len(B))]
    jd3 = [joindeg(A3, B3, rng.standard_normal(4)) for _ in range(3)]
    print(f"m={m}: sticks {len(A)}+{len(B)}, stored best {W[m]['best']}; own lk in R^3: projections {proj}, fan(A) {fan}, fan(B) {fanBA};"
          f" S^3 join degree lk(A,-B') {jd}; join degree of the R^3 pair lifted to S^3 {jd3}", flush=True)
