# Claim E check: inscribe a V-gon in Gamma_a(t) = (cos a e^{ipt}, sin a e^{it}); it is a map on C(V,4) (if facet minors != 0);
# its degree should be +-p/2 (lk = 2 deg = +-p), independent of a; length -> 2 pi as a -> pi/2.
import sys, math, random
sys.path.insert(0, '/home/claude/ref')
from td import *
rng = random.Random(1)
for p in (2, 4, 6):
    for a in (0.6, 1.2, 1.5):
        V = 12 * p + 7
        C = []
        for i in range(V):
            t = 2 * math.pi * i / V + 0.001 * rng.random()
            C.append([int(round(10**7 * x)) for x in (math.cos(a) * math.cos(p * t), math.cos(a) * math.sin(p * t), math.sin(a) * math.cos(t), math.sin(a) * math.sin(t))])
        m = Map(C)
        d1 = m.deg(rng); d2 = m.deg(rng)
        L = 2 * math.pi * math.sqrt(p * p * math.cos(a) ** 2 + math.sin(a) ** 2)
        print(f"p={p} a={a} V={V}: deg = {d1} (second u: {d2}), lk = 2deg = {2*d1}, expected +-{p}; length of Gamma_a = {L:.4f} (2pi = {2*math.pi:.4f})")
