"""Theorem A / wedge identity on the published extremal R^3 examples (rationals scaled to integers)."""
import json
from fractions import Fraction as F
from math import lcm
from geom import *
D = '/home/claude/review65/repo/n4-small-polygon-linking/data/'
def toint(*polys):
    den = 1
    for P in polys:
        for v in P:
            for x in v: den = lcm(den, F(x).denominator)
    return [[tuple(int(F(x) * den) for x in v) for v in P] for P in polys]

def report(name, A, B):
    A, B = toint(A, B)
    lk = lk_R3(A, B); C, K = wedge_counts_R3(A, B)
    L, n = len(A), len(B)
    X = [sum(C[i][j] for i in range(L)) for j in range(n)]
    Y = [sum(C2) for C2 in zip(*wedge_counts_R3(B, A)[0])] if False else None
    Cb, Kb = wedge_counts_R3(B, A)
    Xb = [sum(Cb[i][j] for i in range(n)) for j in range(L)]
    bnd = min((L//2)*n, L*(n//2)) / 2
    print(f"{name}: L={L} n={n} lk={lk} 2lk==sumX:{2*lk==sum(X)} 2lk==sumXb:{2*lk==sum(Xb)} X_j(B-wedges)={X} (max {L//2}) "
          f"Xb(A-wedges)={Xb} (max {n//2}) ThmA={bnd} crossings={sum(map(sum,K))} lk<=cross/4:{4*abs(lk)<=sum(map(sum,K))}")

d = json.load(open(D + 'pentagon_9gon.json'))
report("pentagon-9gon", d['A_pentagon'], d['B_9gon'])
d = json.load(open(D + 'quadrilateral_examples.json'))
for k in sorted(d, key=int):
    try: report(f"quad n={k}", d[k]['A'], d[k]['B'])
    except Degenerate: print("quad", k, "degenerate")
d = json.load(open(D + 'pentagon_family.json'))
A5 = json.load(open(D + 'pentagon_9gon.json'))['A_pentagon']
for k in sorted(d, key=int):
    try: report(f"pent family n={k} (stored lk {d[k]['lk']})", d[k].get('A', A5), d[k]['B'])
    except Degenerate: print("pent", k, "degenerate")
