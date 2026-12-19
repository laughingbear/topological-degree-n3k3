import sys, random, json, glob
from r69 import *
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
tests = []
for f in glob.glob('/home/claude/p577/best*.json') + glob.glob('/home/claude/p581/best*.json'):
    d = json.load(open(f)); tests.append((f.split('/')[-1], [tuple(p) for p in d['P']]))
for V, P in json.load(open('/home/claude/p577/p580_B0_nonconvex.json')): tests.append(('p580', [tuple(p) for p in P]))
for V in range(7, 18): tests.append(('rec', rec(V, rng)))
for V in range(7, 15):
    for _ in range(N): tests.append(('rand', randP(V, rng)))
M = {}
def upd(k, v, n):
    if k not in M or v > M[k][0]: M[k] = (v, n)
cnt = 0; exact_even = [0, 0]
for name, P in tests:
    V = len(P); Q = altQ(P)
    try: R = full(P, rng); RQ = full(Q, rng)
    except Degenerate: continue
    cnt += 1
    x, y, z, wt, a, b = R['x'], R['y'], R['z'], R['wt'], R['a'], R['b']
    xq, yq, zq, wq, aq, bq = RQ['x'], RQ['y'], RQ['z'], RQ['wt'], RQ['a'], RQ['b']
    N0 = V*(V-3)/2
    if V % 2 == 0:
        exact_even[0] += 1; exact_even[1] += (z == zq)
        upd('even |sumA(Q)-sumB(G)|', abs(RQ['sA'] - 2*b), name)
        upd('even refined(III) excess /V', (abs(x)+abs(y)+2*abs(z)+abs(xq)+abs(yq)-N0)/V, name)
        upd('even |wt-2(xq+yq)|', abs(wt - 2*(xq+yq)), name); upd('even |wtQ-2(x+y)|', abs(wq - 2*(x+y)), name)
    else:
        upd('odd |z-zQ|-(V-3)/2', abs(z - zq) - (V-3)/2, name)
        upd('odd |sumA(Q)-sumB(G)|/V', abs(RQ['sA'] - 2*b)/V, name)
        upd('odd |wt-2(xq+yq)|/V', abs(wt - 2*(xq+yq))/V, name); upd('odd |wtQ-2(x+y)|/V', abs(wq - 2*(x+y))/V, name)
    upd('|aQ-b|/V', abs(aq - b)/V, name); upd('|a-bQ|/V', abs(a - bq)/V, name)
    upd('|2xQ-z|-b', abs(2*xq - z) - b, name); upd('(|2xQ-z|-aQ)', abs(2*xq - z) - aq, name)
    upd('|x-xQ|-V^2/4 (per V)', (abs(x - xq) - V*V/4)/V, name)
    upd('|x+xQ|-V^2/4', abs(x + xq) - V*V/4, name)
    upd('|x+y|-a (D)', abs(x + y) - a, name); upd('|wt|-2b', abs(wt) - 2*b, name)
    upd('(C) |x|-sumA/4', abs(x) - R['sA']/4, name)
    if name == 'rec': print('rec V', V, 'x', x, 'y', y, 'z', z, 'wt', wt, '| Q: x', xq, 'y', yq, 'z', zq, 'wt', wq, 'aQ', aq, 'bQ', bq, ' Q-hemi', hemisphere(Q)[0] is not None)
print('polygons', cnt, 'even z==zQ', exact_even)
for k, v in M.items(): print(k, v)
