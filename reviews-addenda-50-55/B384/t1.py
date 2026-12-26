# B384: test of Theorem 1. usage: python3 t1.py KIND N SEED RANGE
import sys, random, math, time
from lib import *

kind, N, seed, R = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rnd = random.Random(seed)
def rp(): return tuple(rnd.randint(-R, R) for _ in range(3))
def pol(r, deg, h): return (round(r*math.cos(math.radians(deg))), round(r*math.sin(math.radians(deg))), h)

def gen():
    if kind == 'disjoint':
        P = [rp() for _ in range(9)]; T = [tuple(P[0:3]), tuple(P[3:6]), tuple(P[6:9])]
    elif kind == 'one':
        P = [rp() for _ in range(8)]; T = [(P[0], P[1], P[2]), (P[0], P[3], P[4]), (P[5], P[6], P[7])]
    elif kind == 'path':
        P = [rp() for _ in range(7)]; T = [(P[0], P[1], P[2]), (P[0], P[3], P[4]), (P[3], P[5], P[6])]
    elif kind == 'tri':
        P = [rp() for _ in range(6)]; T = [(P[0], P[1], P[3]), (P[1], P[2], P[4]), (P[2], P[0], P[5])]
    elif kind == 'common':
        P = [rp() for _ in range(7)]; T = [(P[0], P[1], P[2]), (P[0], P[3], P[4]), (P[0], P[5], P[6])]
    elif kind == 'prism':     # abx, bcy, caz : twisted prism, random twist
        tw = rnd.uniform(-170, 170); h = rnd.randint(2, 9)
        B = [pol(rnd.randint(5, 9), 120*k + rnd.uniform(-15, 15), 0) for k in range(3)]
        X = [pol(rnd.randint(3, 9), 120*k + tw + rnd.uniform(-15, 15), h + rnd.randint(-1, 1)) for k in range(3)]
        T = [(B[0], B[1], X[0]), (B[1], B[2], X[1]), (B[2], B[0], X[2])]
        P = B + X
    elif kind == 'pinwheel':  # corner common to all three, blades turning round it
        c = (0, 0, 0); T = []; P = [c]
        for k in range(3):
            a0 = 120*k - rnd.uniform(-25, 40); a1 = 120*k + 120 + rnd.uniform(-25, 40)
            u = pol(rnd.randint(5, 9), a0, -rnd.randint(0, 5)); w = pol(rnd.randint(5, 9), a1, rnd.randint(0, 5))
            T.append((c, u, w)); P += [u, w]
    if len(set(P)) != len(P): return None
    if not proper(T): return None
    return T

t0 = time.time()
n = nh = nc = nboth = nneither = non = 0
ninf_only = nplane = 0
log = open(f'/home/claude/blitz-D-2026-12-26/readers/B384/t1_{kind}_{seed}_{R}.log', 'w')
while n < N:
    T = gen()
    if T is None: continue
    n += 1
    H, hc = heights(T)
    C, cc = any_cycle3(T)
    if H: nh += 1
    if C:
        nc += 1
        # is some certificate viewpoint in the plane of a triangle / is a cycle seen only from infinity?
        fin = any(cycle(T, o, 'fin')[0] for o in ((0, 1, 2), (0, 2, 1)))
        if not fin: ninf_only += 1
        if cc[1][0] == 'fin' and any(bary_exact(cc[1][1], t) is not None for t in T): nplane += 1
    if H and C: nboth += 1; print('BOTH', T, file=log, flush=True)
    if not H and not C: nneither += 1; print('NEITHER', T, file=log, flush=True)
    # the remark: a viewpoint ON a triangle that is not a corner common to all three never sees a cycle (closed definition)
    common = [x for x in T[0] if x in T[1] and x in T[2]]
    cpt = common[0] if common else None
    for o in ((0, 1, 2), (0, 2, 1)):
        ok, cert = cycle(T, o, 'fin', off=False, on_tri_not=cpt)
        if ok: non += 1; print('ON-TRIANGLE CYCLE', T, o, cert, file=log, flush=True)
print(f'{kind} seed {seed} range {R}: triples {n}, heights {nh}, cycle {nc}, both {nboth}, neither {nneither}, '
      f'cycle from a point on a triangle (not the common corner) {non}, cycles seen only from infinity {ninf_only}, '
      f'certificate viewpoint in a plane of a triangle {nplane}, seconds {time.time()-t0:.0f}')
print('done', n, nh, nc, nboth, nneither, non, file=log, flush=True)
