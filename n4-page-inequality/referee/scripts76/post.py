import sys, random, json, glob, math
sys.path[:0] = ['/home/claude/review76/work', '/home/claude/w46', '/home/claude/arch/review73/work']
from f14 import *
from r69 import rec, screw, randP
rng = random.Random(7620)
def in_cone_pair(H, k, l, d):
    from core import in_cone4
    n = len(H); return in_cone4(d, (H[k], H[(k+1) % n], H[l], H[(l+1) % n]))
def min_count(H, k, nth=200):
    n = len(H); vk, vk1 = H[k], H[(k+1) % n]; u1, u2 = complement_basis(vk, vk1, rng)
    s1 = max(abs(c) for c in u1); s2 = max(abs(c) for c in u2); best = None; r = rand_vec(rng, 10**6)
    for i in range(nth):
        th = math.pi * i / nth + 1e-3
        w = tuple(int(round(10**8*math.cos(th)/s1*x + 10**8*math.sin(th)/s2*y)) for x, y in zip(u1, u2))
        try: c = len(crossings(H, k, w, r))
        except Degenerate: continue
        best = c if best is None else min(best, c)
    return best
# 1) T3 iff test + Lemma 2b exact
iff_fail = tot = b2fail = 0
for lab, H in [('rec13', rec(13, rng)), ('rand12', randP(12, rng)), ('screw16', screw(16, 7, 6, rng)), ('rand20', randP(20, rng))]:
    n = len(H); x = xH(H, rng); HE = poly_edges(H)
    for k in range(n):
        q = rand_vec(rng, 10**6); r = rand_vec(rng, 10**6)
        cr = {c[0]: c for c in crossings(H, k, q, r)}
        d = tuple(10**12*(a+b) + c for a, b, c in zip(H[k], H[(k+1) % n], q))
        om = 0
        for l in range(n):
            if l in (k, (k-1) % n, (k+1) % n): continue
            tot += 1
            a = in_cone_pair(H, k, l, d); b = (l in cr and cr[l][4] > 0)
            if a != b: iff_fail += 1
        om = phi_parts(H, k, q, r)[2]
        tri = (join_count(HE, HE, d) - 2*om) / 2
        if tri + om != x/2: b2fail += 1
print('T3 iff: pairs', tot, 'fails', iff_fail, '; x/2 = tri+omega fails', b2fail, flush=True)
# 2) Cor 1b: x - 1/2 sum_k min_pencil #(H cap S)
for lab, H in [(f'rec{n}', rec(n, rng)) for n in (9, 13, 17, 21, 25)] + [(f'screwE{n}', screw(n, n//2-1, n//2-2, rng)) for n in (12, 20)] + [(f'rand{n}', randP(n, rng)) for n in (12, 20)]:
    x = abs(xH(H, rng)); m = [min_count(H, k) for k in range(len(H))]
    print('Cor1b', lab, 'n', len(H), 'x', x, 'half_sum_min', sum(m)/2, 'x - that', x - sum(m)/2, flush=True)
