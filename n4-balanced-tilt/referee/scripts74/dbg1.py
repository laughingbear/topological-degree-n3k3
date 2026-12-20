import sys, random, json
sys.path.insert(0,'.')
from t5 import *
# reproduce the collection order for seed 7 to get the same screwE10
rng = random.Random(7); L=[]
for V in range(6, 21, 2):
    for _ in range(3): L.append((f'rand{V}', randP(V, rng)))
for V in range(8, 25, 2): L.append((f'screwE{V}', screw(V, V//2-1, V//2-2, rng)))
P = dict(L)['screwE10']; V=len(P)
rng2 = random.Random(5)
A,B = AB(P); mu=[min(x,y) for x,y in zip(A,B)]
for trial in range(6):
    n0 = tilt(vplane(P, min(range(V), key=lambda j: mu[j])), rng2)
    for par in (0,1):
        H, js, sph, ys = plane_table(P, par, n0, rng2); n=len(H)
        K = poly_edges(pertK([neg(p) for p in H], rng2))
        for k in range(n):
            for sa in (1,-1):
                for sb in (1,-1):
                    for g in (0,1):
                        a = ys[k] if sa==1 else neg(ys[k]); b = ys[(k+1)%n] if sb==1 else neg(ys[(k+1)%n])
                        R = analyse_plane(P, js[k], H[k], H[(k+1)%n], a, b, g, K, sph[k], rng2, 40)
                        if not R['simple'] and (R['qrange'] is None or R['qrange']<2):
                            tris, pieces = chain_tris(H[k], H[(k+1)%n], a, b, g)
                            arcs = curve_arcs(P, js[k], H[k], H[(k+1)%n], a, b, pieces)
                            print(trial, par, k, sa, sb, g, R['nx'], R['qrange'], self_crossings(arcs, sph[k]), len(arcs))
