# skip-polygon lune identities: A = perturbed a(Gamma^(2)); budgets #(A cap P_j) vs 2 B_j
import sys, random, glob, json
from r69 import *
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
tests = []
for f in glob.glob('/home/claude/p577/best*.json') + glob.glob('/home/claude/p581/best*.json'):
    d = json.load(open(f)); tests.append((f.split('/')[-1], [tuple(p) for p in d['P']]))
for V in range(7, 16): tests.append(('rec', rec(V, rng)))
for V in range(7, 15):
    for _ in range(N): tests.append(('rand', randP(V, rng)))
mx = {}; bad = {}; n = 0
def upd(k, v, nm):
    if k not in mx or v > mx[k][0]: mx[k] = (v, nm)
for nm, P in tests:
    V = len(P)
    try:
        G = poly_edges(P); aG = poly_edges([neg(p) for p in P]); Gt = tilde_edges(P)
        sk = skip_edges(P); ask = [(neg(u), neg(v)) for (u, v) in sk]
        Pp = perturb(P, rng); A = [(neg(Pp[j-1]), neg(Pp[(j+1) % V])) for j in range(V)]   # perturbed a Gamma^(2)
        x2 = lk_fan(A, G); y2 = lk_fan(A, aG); z2 = lk_fan(A, Gt)
        x2c = lk_fan(G, ask)   # clean x2 (no perturbation needed: disjoint)
        oc = octants(P, A); Sp = tot(oc, PP)[0]; Sm = tot(oc, SPm)[0]; T = tot(oc, TT)[0]; Tp = tot(oc, TTp)[0]
        cnt = [sum(v[1] for v in D.values()) for D in oc]
        Aj, Bj = AB_counts(P)
        b = sum(Bj) / 2; R = full(P, rng)
    except Degenerate: continue
    n += 1
    for k, c in (('S+=2x2-z2', Sp == 2*x2 - z2), ('S-=z2-2y2', Sm == z2 - 2*y2), ('T=y2-x2', T == y2 - x2), ('Tp=y2-x2', Tp == y2 - x2)):
        if not c: bad[k] = bad.get(k, 0) + 1
    upd('max_j (#(A cap P_j) - 2B_j)', max(c - 2*bb for c, bb in zip(cnt, Bj)), nm)
    a2 = sum(cnt) / 2
    upd('full form skip: |2x2-z2|+|z2-2y2|+2|x2-y2| - 4b', abs(2*x2 - z2) + abs(z2 - 2*y2) + 2*abs(x2 - y2) - 4*b, nm)
    upd('|x2 - y2| - b', abs(x2 - y2) - b, nm)
    upd('|x2(pert) - x2(clean)|', abs(x2 - x2c), nm); upd('|x2(clean)-R.x2|', abs(x2c - R['x2']), nm)
    s = 1 if R['x'] > 0 else -1
    upd('exact 2x - a - x2 (x>=0 orient)', 2*abs(R['x']) - R['a'] - (s*x2c if R['x'] else -abs(x2c)), nm)
print('polygons', n, 'identity failures', bad)
for k, v in mx.items(): print(k, v)
