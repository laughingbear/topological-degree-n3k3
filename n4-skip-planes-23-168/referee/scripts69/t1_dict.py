import sys, random, json
from r69 import *
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
bad = {}; n = 0; exc = {}
def chk(name, cond):
    if not cond: bad[name] = bad.get(name, 0) + 1
tests = []
for V in range(5, 16):
    for _ in range(N): tests.append(randP(V, rng))
for V in range(6, 16): tests.append(rec(V, rng))
for P in tests:
    V = len(P)
    try: R = full(P, rng, types=(V <= 13))
    except Degenerate: continue
    n += 1
    x, y, z, wt, x2, y2 = R['x'], R['y'], R['z'], R['wt'], R['x2'], R['y2']
    chk('Sp=2y-z', R['Sp'] == 2*y - z); chk('Sm=z-2xx', R['Sm'] == z - 2*R['xx'])
    exc['|xx-x|'] = max(exc.get('|xx-x|', 0), abs(R['xx'] - x))
    chk('T=xx-y', R['T'] == R['xx'] - y); chk('Tp=xx-y', R['Tp'] == R['xx'] - y)
    exc['T-(x-y)'] = max(exc.get('T-(x-y)', 0), abs(R['T'] - (x - y)), abs(R['Tp'] - (x - y)))
    chk('sum4=0', R['Sp'] + R['Sm'] + R['T'] + R['Tp'] == 0)
    full_I = abs(2*y - z) + abs(2*x - z) + 2*abs(x - y) - 2*R['a']
    exc['fullI-2a'] = max(exc.get('fullI-2a', -1e9), full_I)
    fI1 = abs(R['Sp']) + abs(R['Sm']) + abs(R['T']) + abs(R['Tp']) - 2*R['a']
    exc['fullI(exactlunes)-2a'] = max(exc.get('fullI(exactlunes)-2a', -1e9), fI1)
    exc['circ |x+y-z|-a'] = max(exc.get('circ |x+y-z|-a', -1e9), abs(x + y - z) - R['a'])
    # Lemma D
    chk('D=2y-y2', R['D'][0] == 2*y - y2); chk('-Dp=y2-z', R['mDp'][0] == y2 - z)
    chk('-D=x2-2xx', R['mD'][0] == x2 - 2*R['xx']); chk('Dp=z-x2', R['Dp'][0] == z - x2)
    if 'types' in R:
        T = R['types']; tsum = sum(T.values())
        chk('eps=sumT', tsum == R['eps'])
        exc['|eps-(x+y-2z+wt/2)|/V'] = max(exc.get('|eps-(x+y-2z+wt/2)|/V', 0), abs(R['eps'] - (x + y - 2*z + wt/2)) / V)
print('seed', sys.argv[1], 'polygons', n, 'failures', bad); print('max', exc)
