# B385: exact illustration of the ORDER LEMMA on stored families (own program)
import json
from fractions import Fraction as Fr
from itertools import combinations
from geom import *
D = "/home/claude/blitz-D-2026-12-26/step5/cp-break/"
def clip(poly, a, b):   # keep the part of poly on the left of a->b (closed)
    out = []
    side = lambda p: (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0])
    for i in range(len(poly)):
        p, q = poly[i], poly[(i+1) % len(poly)]; sp, sq = side(p), side(q)
        if sp >= 0: out.append(p)
        if (sp > 0 and sq < 0) or (sp < 0 and sq > 0):
            t = Fr(sp, sp-sq); out.append((p[0]+t*(q[0]-p[0]), p[1]+t*(q[1]-p[1])))
    return out
def area2(poly): return sum(poly[i][0]*poly[(i+1) % len(poly)][1] - poly[(i+1) % len(poly)][0]*poly[i][1] for i in range(len(poly)))
def interp(z, h, T, o):
    i, j, k = T; zz = z + [o]; n = len(z)
    OT = O(z, i, j, k)
    return (h[i]*O(zz, n, j, k) + h[j]*O(zz, i, n, k) + h[k]*O(zz, i, j, n)) / Fr(OT)
for f in ["rule_real_4_3", "rule_real_3_3", "rule_ordered_3_3"] + ["r2_m%d" % m for m in range(15, 21)]:
    J = json.load(open(D+f+".json")); z = [(Fr(a), Fr(b)) for a, b in J["z"]]; s = J["s"]; t = J["t"]; m = J["m"]; d = [t[i]-s[i] for i in range(m)]
    fam = [tuple(sorted(T)) for T in J["family"]]; iv = {T: clip01(life(z, s, d, T)) for T in fam}
    npairs = 0; nov = 0; bad = 0; strict = 0; notdisj = 0
    for T, U in combinations(fam, 2):
        npairs += 1
        poly = [z[i] for i in T]
        for x in range(3): poly = clip(poly, z[U[x]], z[U[(x+1) % 3]]) if poly else poly
        if len(poly) < 3 or area2(poly) == 0: continue
        nov += 1
        o = (sum(p[0] for p in poly)/len(poly), sum(p[1] for p in poly)/len(poly))
        if not (iv[T][1] <= iv[U][0] or iv[U][1] <= iv[T][0]): notdisj += 1; continue
        E, L = (T, U) if iv[T][1] <= iv[U][0] else (U, T)
        dE, dL = interp(z, d, E, o), interp(z, d, L, o)
        if dE < dL: bad += 1
        if dE > dL: strict += 1
        # the two inequalities of the lemma at explicit times
        th1 = (iv[E][0]+iv[E][1])/2; th2 = (iv[L][0]+iv[L][1])/2
        sE, sL = interp(z, s, E, o), interp(z, s, L, o)
        if not (sE+th1*dE <= sL+th1*dL and sL+th2*dL <= sE+th2*dE): bad += 1
    print("%-18s family %2d, pairs %3d, overlapping (positive common area) %3d, life intervals not disjoint %d, order lemma violated %d, strict %d" % (f, len(fam), npairs, nov, notdisj, bad, strict))
