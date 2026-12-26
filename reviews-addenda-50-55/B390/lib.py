# COLD READER B390. Own rules, written from the mathematics (first author's code NOT read).
# Conventions.
#  Corners 0..n-1 counterclockwise, strictly convex.  O(p,q,r) > 0 for p<q<r.
#  Quadruple Q = (i<j<k<l):  F_Q(h) = O(jkl) h_i - O(ikl) h_j + O(ijl) h_k - O(ijk) h_l.
#    F_Q(h) > 0  <=>  diagonal jl is the lower edge ("state +"),  F_Q(h) < 0 <=> diagonal ik is lower ("state -").
#  direction dir_Q = sign F_Q(d); change time tau_Q = -F_Q(s)/F_Q(d); state at t = dir_Q if t > tau_Q else -dir_Q.
#  (M) triangle T lower face at t  <=>  for every other corner v, with Q = sorted(T+v) and p = position of v in Q (0..3):
#       the lower diagonal is the one NOT through v:  p even -> state + (jl),  p odd -> state - (ik).
#  (R5) five corners w0<w1<w2<w3<w4; x-th quadruple = five-set minus w_x; directions D_x, times tau_x.
#       D has at most one sign change along x = 0..4 (prefix P one sign, suffix S the other), and
#       FORWARD: tau increasing inside S, S before P, increasing inside P (a cyclic shift of 0,1,2,3,4), or
#       BACKWARD: tau decreasing inside P, P before S, decreasing inside S (a cyclic shift of 4,3,2,1,0).
#       2 (sense) x 5 (cut) x 2 (overall sign) = 20 types.
from fractions import Fraction as Fr
from itertools import combinations, permutations
import random

def O(p, q, r): return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])

def Fq(Z, Q, h):
    i, j, k, l = Q
    return O(Z[j], Z[k], Z[l])*h[i] - O(Z[i], Z[k], Z[l])*h[j] + O(Z[i], Z[j], Z[l])*h[k] - O(Z[i], Z[j], Z[k])*h[l]

def types20():
    """list of (dirs tuple of +-1 for x=0..4, order tuple = x's sorted by time)"""
    out = []
    for p in range(0, 5):            # prefix P = {0..p-1}, suffix S = {p..4}; p=0: P empty
        for sg in (1, -1):           # sign of the suffix S
            dirs = tuple([-sg]*p + [sg]*(5-p))
            fwd = tuple(list(range(p, 5)) + list(range(0, p)))
            bwd = tuple(list(range(p-1, -1, -1)) + list(range(4, p-1, -1)))
            out.append((dirs, fwd)); out.append((dirs, bwd))
    assert len(set(out)) == 20
    return out
TYPES = types20()
TYPESET = set(TYPES)

def compact_ok(dirs, tau):
    """second, independent form of R5 used inside z3: 'at most one direction change' + cyclic descents"""
    ch = [dirs[x] != dirs[x+1] for x in range(4)]
    if sum(ch) > 1: return False
    f = all((dirs[x] == dirs[x+1]) == (tau[x] < tau[x+1]) for x in range(4)) and ((dirs[0] == dirs[4]) == (tau[0] < tau[4]))
    b = all((dirs[x] == dirs[x+1]) == (tau[x] > tau[x+1]) for x in range(4)) and ((dirs[0] == dirs[4]) == (tau[0] > tau[4]))
    return f or b

def rand_polygon(n, rng, R=2000):
    """random strictly convex whole-number polygon, counterclockwise"""
    import math
    while True:
        ang = sorted(rng.uniform(0, 2*math.pi) for _ in range(n))
        rx, ry = rng.randint(R//2, R), rng.randint(R//2, R)
        Z = [(int(round(rx*math.cos(a))) + rng.randint(-3, 3), int(round(ry*math.sin(a))) + rng.randint(-3, 3)) for a in ang]
        if all(O(Z[i], Z[j], Z[k]) > 0 for i, j, k in combinations(range(n), 3)): return Z

def change_data(Z, s, d):
    """exact: for every quadruple (dir, tau); None if not in general position"""
    n = len(Z); data = {}
    for Q in combinations(range(n), 4):
        fd = Fq(Z, Q, d); fs = Fq(Z, Q, s)
        if fd == 0: return None
        data[Q] = (1 if fd > 0 else -1, Fr(-fs, 1)/Fr(fd, 1))
    return data

def is_lower_face(Z, h, T):
    """direct test with planes (independent of the quadruple rules)"""
    a, b, c = T; D = O(Z[a], Z[b], Z[c])
    for v in range(len(Z)):
        if v in T: continue
        val = D*h[v] - O(Z[v], Z[b], Z[c])*h[a] - O(Z[a], Z[v], Z[c])*h[b] - O(Z[a], Z[b], Z[v])*h[c]
        if not val > 0: return False
    return True

def member_reqs(T, n):
    """list of (Q, required state +1/-1) for triangle T among n corners"""
    out = []
    for v in range(n):
        if v in T: continue
        Q = tuple(sorted(T + (v,))); p = Q.index(v)
        out.append((Q, 1 if p % 2 == 0 else -1))
    return out

def state(data, Q, t):
    dr, tau = data[Q]
    assert t != tau
    return dr if t > tau else -dr
