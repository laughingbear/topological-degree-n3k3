# TEST 3: how large do families get inside the class s = 1 (placing divisions)?
import random, itertools, math, time
from geo import *
rng = random.Random(38203)

def fam(P):
    r = placing(P)
    if r is None: return None
    return max_family(triangles_of(r[0]))[0]

def near_sphere(n, R, rng):
    out = []
    while len(out) < n:
        v = [rng.gauss(0, 1) for _ in range(3)]
        l = math.sqrt(sum(x * x for x in v))
        out.append(tuple(round(R * x / l) for x in v))
    return out

print("A. structured orders, larger n (N = exact largest family; N/n; N/n^1.5)")
for name, gen in (("moment curve (t,t^2,t^3), order t=1..n", lambda n: [(t, t*t, t**3) for t in range(1, n + 1)]),
                  ("paraboloid (x,y,x^2+y^2), random points, random order", lambda n: [(x, y, x*x + y*y) for (x, y) in [(rng.randint(-300, 300), rng.randint(-300, 300)) for _ in range(n)]]),
                  ("random points near a sphere, random order", lambda n: near_sphere(n, 2000, rng))):
    for n in (12, 20, 30, 40):
        best = None
        for rep in range(3 if n <= 30 else 2):
            while True:
                P = gen(n)
                if len(set(P)) == n and (n > 20 or general_position(P)): break
            N = fam(P)
            if N is not None: best = max(best or 0, N)
        print("  %-55s n=%2d  N=%s  N/n=%.2f  N/n^1.5=%.3f" % (name, n, best, best / n, best / n ** 1.5))

print("B. hill climbing over positions and orders (points kept outside the hull of earlier ones), exact N each step")
for n in (8, 9, 10, 11, 12, 13, 14):
    t0 = time.time(); bestall = 0
    for restart in range(3):
        while True:
            P = near_sphere(n, 60, rng) if restart else rand_points(n, 40, rng)
            if len(set(P)) == n and general_position(P) and placing(P) is not None: break
        cur = fam(P); it = 0
        while it < 250 and time.time() - t0 < 45:
            it += 1
            Q = list(P)
            mv = rng.random()
            if mv < 0.3:
                i, j = rng.sample(range(n), 2); Q[i], Q[j] = Q[j], Q[i]
            elif mv < 0.7:
                i = rng.randrange(n); Q[i] = tuple(c + rng.randint(-8, 8) for c in Q[i])
            else:
                i = rng.randrange(n); Q[i] = tuple(rng.randint(-60, 60) for _ in range(3))
            if len(set(Q)) < n or not general_position(Q): continue
            v = fam(Q)
            if v is not None and v >= cur: P, cur = Q, v
        bestall = max(bestall, cur)
    print("  n=%2d best N found=%2d   n(n-1)/6=%2d   N/n=%.2f" % (n, bestall, n * (n - 1) // 6, bestall / n))
