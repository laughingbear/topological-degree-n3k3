# static: fully/partially doubled records and screws at larger V: sigma, Smu/2, b, x(ev) vs 1/2 Sum beta
import random
from fractions import Fraction as Fr
from r70 import *
from dbl import doubled
rng = random.Random(5)
for n in (9, 13, 17, 21):
    for m in (n, n//2):
        P = doubled(n, m, rng, 1e-2, 'next', base=rec(n, rng)); V = len(P)
        if V % 2: P = P[:-1] if False else P
        if V % 2: continue
        try:
            A, B = AB_counts(P); mu = [min(a, b) for a, b in zip(A, B)]
            e, o = halves(P); Ee, Eo = edges_of(e), edges_of(o)
            xe = lk_fan(Ee, aedges(Ee)); xo = lk_fan(Eo, aedges(Eo))
            be = [crossings(P, j, Ee) for j in range(1, V, 2)]; bo = [crossings(P, j, Eo) for j in range(0, V, 2)]
        except Degenerate: continue
        print(f'dbl n={n} m={m} V={V}: sigma={xe+xo} Smu/2={sum(mu)/2} b={sum(B)/2} | x(ev)={xe} Sb_odd/2={sum(be)/2} minb={min(be)} | x(od)={xo} Sb_ev/2={sum(bo)/2} minb={min(bo)}', flush=True)
for V in (20, 30, 40):
    P = screw(V, V//2-1, V//2-2, rng)
    A, B = AB_counts(P); mu = [min(a, b) for a, b in zip(A, B)]
    e, o = halves(P); Ee, Eo = edges_of(e), edges_of(o)
    xe = lk_fan(Ee, aedges(Ee)); xo = lk_fan(Eo, aedges(Eo))
    be = [crossings(P, j, Ee) for j in range(1, V, 2)]
    print(f'screwE V={V}: sigma={xe+xo} Smu/2={sum(mu)/2} b={sum(B)/2} x(ev)={xe} Sb/2={sum(be)/2}', flush=True)
