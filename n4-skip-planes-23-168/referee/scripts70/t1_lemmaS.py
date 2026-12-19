import sys, random, glob, json, time
from r70 import *
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
tests = []
for f in glob.glob('/home/claude/p577/best*.json') + glob.glob('/home/claude/p581/best*.json') + glob.glob('/home/claude/review69/work/c69best_*.json'):
    d = json.load(open(f)); tests.append((f.split('/')[-1], [tuple(p) for p in d['P']]))
for V, P in json.load(open('/home/claude/p577/p580_B0_nonconvex.json')): tests.append(('p580', [tuple(p) for p in P]))
for V in range(7, 18, 2): tests.append(('rec%d' % V, rec(V, rng)))
for V in range(6, 17):
    for (al, be) in [(1, 3), (V//2 - 1, V//2 - 2), (2, 5)]:
        tests.append(('screw%d_%d_%d' % (V, al, be), screw(V, al, be, rng)))
for V in range(6, 17):
    for _ in range(N): tests.append(('rand%d' % V, randP(V, rng)))
fails = {}; mx = {}; n = 0; t0 = time.time()
def upd(k, v, nm):
    if k not in mx or v > mx[k][0]: mx[k] = (v, nm)
for nm, P in tests:
    try: R = lemmaS(P)
    except Degenerate: continue
    n += 1; V = R['V']
    if R['x2'] != R['x2_rev']: fails['x2 sym'] = fails.get('x2 sym', 0) + 1
    keys = ['S1', 'S2'] if V % 2 == 0 else ['S3']
    for k in keys:
        if R[k] != 0: fails[k] = fails.get(k, 0) + 1; print('FAIL', k, nm, R[k], flush=True)
    for k in ('budget_excess', 'alt_excess', 'mpar_excess', 'mx_excess', 'S3_bound_excess'):
        if k in R: upd(k + ('_ev' if V % 2 == 0 else '_odd'), R[k], nm)
    if V % 2 == 0:
        if R['lk_ev_aod'] != R['lk_od_aev']: fails['ev/od sym'] = fails.get('ev/od sym', 0) + 1
    if nm.startswith('rec') or nm.startswith('screw') or not nm.startswith('rand'):
        print(nm, V, 'x', R['x'], 'x2', R['x2'], 'b', R['b'], 'sigma', R['sigma'], 'tau', R.get('tau'), 'mpar', R.get('mpar', R.get('msum')), 'mx', R.get('mx'), 'halfsummin', R['halfsummin'], flush=True)
print('polygons', n, 'fails', fails, 'time %.0fs' % (time.time() - t0))
for k, v in sorted(mx.items()): print('max', k, v)
