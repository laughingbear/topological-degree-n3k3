import sys, random, json, glob
from r69 import *
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); extra = sys.argv[3:]
tests = []
for f in glob.glob('/home/claude/p577/best*.json') + glob.glob('/home/claude/p581/best*.json') + glob.glob('/home/claude/review69/work/c69best_*.json') + extra:
    d = json.load(open(f)); tests.append((f.split('/')[-1], [tuple(p) for p in d['P']]))
for V, P in json.load(open('/home/claude/p577/p580_B0_nonconvex.json')): tests.append(('p580', [tuple(p) for p in P]))
for V in range(7, 18): tests.append(('rec', rec(V, rng)))
for V in range(8, 16):
    for _ in range(N): tests.append(('rand', randP(V, rng)))
hdr = 'name V | x y z wt | x2 y2 | s+ (signed, sum|.|, count) | s- (..) | a b | z-b x2-b s+-b unsb/b'
print(hdr)
agg = {}
def upd(k, v, name):
    if k not in agg or v > agg[k][0]: agg[k] = (v, name)
for name, P in tests:
    V = len(P)
    try: R = full(P, rng)
    except Degenerate: continue
    sg_ = 1 if R['x'] > 0 else (-1 if R['x'] < 0 else 0)
    x, y, z, wt, x2, y2 = R['x'], R['y'], R['z'], R['wt'], R['x2'], R['y2']
    sp, sm = R['Dp'], R['mDp']; a, b = R['a'], R['b']
    def ori(q): return sg_*q if sg_ else abs(q)
    uns = sp[2] + sm[2]
    print(name, V, '|', x, y, z, wt, '|', x2, y2, '|', sp, '|', sm, '|', a, b, '|', ori(z) - b, ori(x2) - b, ori(sp[0]) - b, (uns / b if b else 'inf(b=0) uns=%d' % uns))
    upd('z-b (x>=0)', ori(z) - b, name); upd('x2-b', ori(x2) - b, name); upd('|x2|-b', abs(x2) - b, name); upd('|y2|-b', abs(y2) - b, name)
    upd('s+-b', ori(sp[0]) - b, name); upd('|s+|-b', abs(sp[0]) - b, name); upd('|s-|-b', abs(sm[0]) - b, name)
    upd('uns-2b', uns - 2*b, name); upd('uns-4b', uns - 4*b, name); upd('uns-2b per V', (uns - 2*b)/V, name); upd('wt-2b (x>=0)', ori(wt) - 2*b, name)
    upd('sum|I(D\')|+sum|I(-D\')| - 2b', sp[1] + sm[1] - 2*b, name)
    if b > 0: upd('uns/b (b>0)', uns / b, name)
    if b > 0 and b < 3*V: upd('uns/V at small b (b<3V)', uns / V, name)
print('---- maxima over', len(tests), 'polygons')
for k, v in agg.items(): print(k, v)
