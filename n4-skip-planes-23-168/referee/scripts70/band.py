import math, random
import numpy as np
from r69 import *
def curve(rng, K=3, amp=0.3):
    cz = [(rng.gauss(0, amp)/ (k+1), rng.gauss(0, amp)/(k+1)) for k in range(1, K+1)]
    cr = [(rng.gauss(0, amp)/(k+1), rng.gauss(0, amp)/(k+1)) for k in range(1, K+1)]
    def c(t):
        th = t + sum(a*math.sin(k*t)+b*math.cos(k*t) for k,(a,b) in enumerate(cr,1))*0.5
        zz = sum(a*math.sin(k*t)+b*math.cos(k*t) for k,(a,b) in enumerate(cz,1))
        v = np.array([math.cos(th), math.sin(th), zz]); return v/np.linalg.norm(v)
    return c
def band(V, rng, fac=1.0, K=3, amp=0.3, jit=0.0, S=10**6):
    c = curve(rng, K, amp); ts = [2*math.pi*k/V for k in range(V)]
    pts = []
    L = sum(np.linalg.norm(c(ts[(k+1)%V]) - c(ts[k])) for k in range(V))
    w = fac * L / V
    for k, t in enumerate(ts):
        p = c(t); dp = (c(t+1e-5) - c(t-1e-5)); n = np.cross(p, dp); n /= np.linalg.norm(n)
        q = p + ((-1)**k) * w * n * 0.5 + jit * w * np.array([rng.gauss(0,1) for _ in range(3)])
        q /= np.linalg.norm(q)
        pts.append(q)
    U = [tuple(int(round(S*f)) for f in (q[0], q[1], q[2], 1.0)) for q in pts]
    # random linear map to avoid special position (keeps B, hemisphere properties: projective invariant)
    M = [[rng.randint(-5, 5) for _ in range(4)] for _ in range(4)]
    while abs(round(np.linalg.det(np.array(M, float)))) < 1: M = [[rng.randint(-5, 5) for _ in range(4)] for _ in range(4)]
    U = [tuple(sum(M[i][k]*u[k] for k in range(4)) for i in range(4)) for u in U]
    G = [u if k % 2 == 0 else neg(u) for k, u in enumerate(U)]
    return G
if __name__ == '__main__':
    rng = random.Random(1)
    for fac in (0.5, 1.0, 1.5, 2.0, 3.0):
        ok = 0; tot = 0
        for V in (10, 12, 16):
            for _ in range(5):
                P = band(V, rng, fac)
                try: A, B = AB_counts(P)
                except Degenerate: continue
                tot += 1; ok += (sum(B) == 0)
        print(fac, ok, tot)
