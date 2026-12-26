import sys, geo, comb
from fractions import Fraction
from collections import Counter
import multiprocessing as mp

def check_geo(P, name, shadow=False):
    V = len(P); chi = geo.chirotope(P); F = geo.facets(chi, V)
    r = comb.analyse(F, V)
    out = {}
    out['name'] = name; out['V'] = V; out['E'] = r['E']; out['F'] = r['F']; out['E3'] = r['E3']; out['m'] = r['m']
    out['neighborly'] = (r['E'] == V*(V-1)//2); out['Fok'] = (r['F'] == V*(V-3)//2)
    m = r['m']
    out['id2'] = (3*r['E3'] == r['F'] - m[0] + m[2]) and sum(m[3:]) == 0
    out['r2fail'] = r['r2_fail']; out['share2'] = r['r2_share2']; out['share3'] = r['r2_share3']
    out['r1'] = r['r1_hist']; out['side_sum_eq_2m2'] = (r['side_sum'] == 2*m[2])
    out['bound'] = (2*r['E3'] <= r['F'])
    if shadow:
        out['shadow'] = shadow_check(chi, V, r['d3'])
    return out

def circuit(chi, six):
    s = sorted(six); c = {}
    for i in range(6):
        rest = tuple(s[:i]+s[i+1:])
        c[s[i]] = (-1)**(i+1) * chi[rest]
    return c

def shadow_ok(chi, V, v, u, L):
    x, y, z = sorted(L)
    for w in range(V):
        if w in (v, u, x, y, z): continue
        c = circuit(chi, (v, u, x, y, z, w))
        if not (c[w] == c[v] == c[u] == -c[x] == -c[y] == -c[z]): return False
    return True

def shadow_check(chi, V, d3):
    from itertools import combinations
    bad_fwd = 0; bad_conv = 0; n_conv = 0
    for e, L in d3.items():
        if not shadow_ok(chi, V, e[0], e[1], L): bad_fwd += 1
    for v, u in combinations(range(V), 2):
        for L in combinations([p for p in range(V) if p not in (v, u)], 3):
            if shadow_ok(chi, V, v, u, L):
                n_conv += 1
                if d3.get((v, u)) != frozenset(L): bad_conv += 1
    return (len(d3), bad_fwd, n_conv, bad_conv)

def load_frac(fn):
    res = []
    for ln in open(fn):
        if ln.strip():
            i, P = geo.parse_fraclist(ln); res.append((fn.split('/')[-1]+':'+i, P))
    return res

def load_int(fn, ncol4=True):
    P = []
    for ln in open(fn):
        if ln.startswith('#') or not ln.strip(): continue
        a = [int(t) for t in ln.split()]
        P.append(a[:4] + [1])
    return P

def job(args):
    name, P, sh = args
    return check_geo(P, name, sh)

if __name__ == '__main__':
    which = sys.argv[1]
    D = '../data/'
    tasks = []
    if which == 'records':
        import glob
        for fn in sorted(glob.glob(D+'E3_V*.txt')):
            tasks.append((fn.split('/')[-1], load_int(fn), True))
    elif which == 'n12':
        tasks = [(n, P, False) for n, P in load_frac(D+'n12s.txt')]
    elif which == 'n10':
        tasks = [(n, P, True) for n, P in load_frac(D+'neighborly10_4inscribed.txt')]
    elif which == 'n11':
        tasks = [(n, P, False) for n, P in load_frac(D+'neighborly11_4inscribed.txt')]
    with mp.Pool(2) as pool:
        res = pool.map(job, tasks, chunksize=50)
    agg = Counter()
    for o in res:
        agg['shapes'] += 1
        for k in ('neighborly', 'Fok', 'id2', 'side_sum_eq_2m2', 'bound'):
            if not o[k]: agg['FAIL_'+k] += 1
        if o['r2fail']: agg['FAIL_R2'] += 1
        agg['share2_pairs'] += o['share2']; agg['share3_pairs'] += o['share3']
        for c, n in o['r1'].items(): agg['r1_%d' % c] += n
        if 'shadow' in o:
            a, b, c, d = o['shadow']; agg['sh_d3'] += a; agg['sh_badfwd'] += b; agg['sh_conv'] += c; agg['sh_badconv'] += d
    print(which, dict(agg))
    E3c = Counter(o['E3'] for o in res); print('E3 distribution', sorted(E3c.items()))
    print('max E3', max(o['E3'] for o in res), 'max m2', max(o['m'][2] for o in res))
    if which == 'records':
        for o in res: print(o['name'], o['V'], o['E'], o['F'], 'E3', o['E3'], 'm', o['m'][:3], 'r1', o['r1'], 'F/2', o['F']/2)
