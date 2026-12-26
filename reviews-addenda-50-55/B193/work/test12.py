# B193 tests for claims 1 and 2 (P686 sec 4, P692 sec 4). Exact integers / Fractions.
import sys, random, time, json
from fractions import Fraction as Fr
from itertools import combinations
from geo import *
from analyse import analyse, lam

def rand_shape(rng, n, kind):
    while True:
        if kind == 'sphere':
            pts = []
            for _ in range(n):
                g = [rng.gauss(0, 1) for _ in range(4)]; r = sum(x*x for x in g)**0.5
                pts.append(tuple(int(round(1000*x/r)) for x in g))
        elif kind == 'cube':
            pts = [tuple(rng.randint(-50, 50) for _ in range(4)) for _ in range(n)]
        elif kind == 'cyclic':
            ts = sorted(rng.sample(range(-12, 13), n))
            pts = [(t, t*t, t**3, t**4) for t in ts]
        elif kind == 'pertcyc':
            ts = sorted(rng.sample(range(-9, 10), n))
            pts = [(t*40 + rng.randint(-6, 6), t*t*8 + rng.randint(-6, 6), t**3 + rng.randint(-6, 6), t**4//4 + rng.randint(-6, 6)) for t in ts]
        if len(set(pts)) < n: continue
        cfg = Config(pts)
        if not cfg.general_position(): continue
        F = cfg.facets(range(n)); used = sorted(set(x for f in F for x in f))
        pts2 = [pts[i] for i in used]
        if len(pts2) < 6: continue
        cfg2 = Config(pts2)
        if not cfg2.general_position(): continue
        return cfg2

def rand_map(rng, V, R=20):
    while True:
        C = [tuple(rng.randint(-R, R) for _ in range(4)) for _ in range(V)]
        Cm = Map(C)
        if all(Cm.phi(t) != 0 for t in combinations(range(V), 4)): return Cm

def rand_u(rng, Cm):
    V = len(Cm.C)
    while True:
        u = tuple(rng.randint(-10**6, 10**6) for _ in range(4))
        ok = True
        for t in combinations(range(V), 3):
            if det([Cm.C[i] for i in t] + [u]) == 0: ok = False; break
        if ok: return u

import math
def trig_map(rng, V):
    while True:
        a = rng.randint(1, V-1); b = rng.randint(1, V-1)
        sh = rng.random()
        C = [tuple(int(round(1000*x)) + rng.randint(-7, 7) for x in (math.cos(2*math.pi*a*v/V+sh), math.sin(2*math.pi*a*v/V+sh), math.cos(2*math.pi*b*v/V), math.sin(2*math.pi*b*v/V))) for v in range(V)]
        Cm = Map(C)
        if all(Cm.phi(t) != 0 for t in combinations(range(V), 4)): return Cm

def best_trig(rng, cfg, tries=60):
    V = cfg.n; K = cfg.facets(range(V)); u = rand_u_simple(rng)
    best = None
    for _ in range(tries):
        Cm = trig_map(rng, V)
        d = 0; bad = False
        for f, o in K.items():
            cs = coeff_signs(Cm, f, u)
            if 0 in cs: bad = True; break
            if min(cs) > 0: d += o*Cm.phi(f)
        if bad: continue
        if best is None or abs(d) > best[0]: best = (abs(d), Cm)
    return best[1]

def rand_u_simple(rng):
    return tuple(rng.randint(-10**6, 10**6) for _ in range(4))

def climb(rng, cfg, Cm, steps):
    """greedy: change one vector at a time, keep if |degree| does not drop (degree at fixed u)."""
    V = cfg.n; K = cfg.facets(range(V)); u = rand_u(rng, Cm)
    def deg(Cm):
        d = 0
        for f, o in K.items():
            cs = coeff_signs(Cm, f, u)
            if min(cs) > 0: d += o*Cm.phi(f)
        return d
    best = abs(deg(Cm)); C = list(Cm.C)
    for _ in range(steps):
        i = rng.randrange(V); old = C[i]
        sc = max(abs(x) for x in old) + 1
        if rng.random() < 0.6: C[i] = tuple(x + rng.randint(-sc//8-1, sc//8+1) for x in old)
        else: C[i] = tuple(rng.randint(-sc, sc) for _ in range(4))
        Cn = Map(list(C))
        if any(Cn.phi(t) == 0 for t in combinations(range(V), 4)): C[i] = old; continue
        try:
            if 0 in [x for f in K for x in coeff_signs(Cn, f, u)]: C[i] = old; continue
        except Exception: C[i] = old; continue
        dn = abs(deg(Cn))
        if dn >= best: best = dn
        else: C[i] = old
    return Map(list(C))

def check(cfg, Cm, rng, nu=3, log=None):
    V = cfg.n
    us = [rand_u(rng, Cm) for _ in range(nu)]
    R = analyse(cfg, Cm, us)
    d, p, q, E, I, M, E3 = R['d'], R['p'], R['q'], R['E'], R['I'], R['M'], R['E3']
    out = {}
    # ---- claim 1
    for v, c in R['corner'].items():
        N = c['N']
        assert Fr(c['w']) == Fr(c['mv'] - 2 - c['qv'], 2) + Fr(N[1] - N[3], 2), ('identity', v, c)
        nj = c['nj']
        assert nj[3] + 2*nj[4] == nj[1] + 2*nj[0] + 2*c['iv'] - 2
        assert nj[1] <= c['lv']
        assert N[1] <= c['lv'] + 2*c['iv'] - 2 + c['qv'], ('N1 bound', v, c)
        out.setdefault('cs', []).append(c['lv'] + 2*c['iv'] - 2 + c['qv'] - N[1])
    sw = sum(c['w'] for c in R['corner'].values())
    A1s = set()
    for A in R['Ak']:
        assert sw == 4*d + A[1]; assert A[1] == A[3]; A1s.add(A[1])
    assert len(A1s) == 1
    A1 = A1s.pop()
    # Theorem 2 (with reflection when d < 0: q -> p)
    qq = q if d >= 0 else p
    slack2 = Fr(E - 2*V + I + E3) + Fr(qq, 2) - 4*abs(d)
    assert slack2 >= 0, ('Theorem 2 fails', d, E, V, I, E3, q)
    # also 4d <= sum w + q/2 (step)
    assert 4*d <= sw + Fr(q, 2) or d < 0
    # I <= 3M (V>=7), multiplicity
    mult = max(R['newedge'].values()) if R['newedge'] else 0
    assert mult <= 4
    if V >= 7: assert mult <= 3, ('mult', mult)
    assert I <= (3 if V >= 7 else 4)*M
    # Theorem 1 of P686
    assert 12*abs(d) <= 2*V*V - 7*V
    # ---- claim 2
    D = Fr(A1) + Fr(q, 2)
    assert D >= 0
    pairs = R['pairs']
    even = sum(1 for (v, T, L, sT, a, c) in pairs if sum(1 for x in L.values() if x > 0) % 2 == 0)
    K, sg = R['K'], R['sg']
    for u in us:
        # D term by term
        Dt = Fr(0)
        for f in K:
            neg = coeff_signs(Cm, f, u).count(-1)
            if sg[f] > 0 and neg % 2 == 1: Dt += Fr(1, 2)
            if sg[f] < 0 and neg % 2 == 0: Dt += Fr(1, 2)
        assert Dt == D
        H = Fr(0)
        for (v, T, L, sT, a, c) in pairs:
            neg = coeff_signs(Cm, T, u).count(-1)
            if sT > 0 and neg % 2 == 1: H += Fr(1, 2)
            if sT < 0 and neg % 2 == 0: H += Fr(1, 2)
        assert 2*H + even == 8*D + I - V, ('(4.1)', H, even, D, I, V)
        # Theorem D directly: D(P-v) from its own facets
        sumDv = Fr(0)
        for v in range(V):
            rest = [x for x in range(V) if x != v]
            Kv = cfg.facets(rest); A1v = 0; qv = 0
            for f, o in Kv.items():
                s = o*Cm.phi(f)
                if s < 0: qv += 1
                neg = coeff_signs(Cm, f, u).count(-1)
                if neg == 1: A1v += s
            sumDv += Fr(A1v) + Fr(qv, 2)
        assert D - sumDv/V == Fr(even + V - I, 2*V), ('Theorem D', D, sumDv, even, V, I)
    # Theorem C gap identity
    sdef = sum(a - 1 - 3*c for (v, T, L, sT, a, c) in pairs)
    assert 2*V*V - 12*d == 7*V + 4*M - I + Fr(5, 2)*q + 3*D + sdef
    # product rule form: odd # positive lambda  <=> chi(S) * prod phi(S - i) == eps, eps constant
    eps = set()
    for (v, T, L, sT, a, c) in pairs:
        S = tuple(sorted(T + (v,)))
        pr = cfg.chi5(S)
        for i in S: pr *= Cm.phi(tuple(x for x in S if x != i))
        odd = sum(1 for x in L.values() if x > 0) % 2 == 1
        eps.add(pr if odd else -pr)
    assert len(eps) <= 1
    return dict(cs0=sum(1 for x in out['cs'] if x == 0), csn=len(out['cs']), V=V, E=E, M=M, I=I, E3=E3, d=d, q=q, D=str(D), even=even, slack2=str(slack2), mult=mult, eps=list(eps), npairs=len(pairs))

if __name__ == '__main__':
    seed = int(sys.argv[1]); nshapes = int(sys.argv[2]); kinds = sys.argv[3].split(',')
    nmin, nmax = int(sys.argv[4]), int(sys.argv[5]); maps = int(sys.argv[6]); climbsteps = int(sys.argv[7])
    rng = random.Random(seed); t0 = time.time(); cnt = 0; minslack = None; stats = []
    epsall = set()
    for s in range(nshapes):
        kind = kinds[s % len(kinds)]
        cfg = rand_shape(rng, rng.randint(nmin, nmax), kind)
        for m in range(maps):
            if m % 3 == 0: Cm = rand_map(rng, cfg.n)
            elif m % 3 == 1: Cm = best_trig(rng, cfg)
            else:
                Cm = trig_map(rng, cfg.n)
                if climbsteps: Cm = climb(rng, cfg, Cm, climbsteps)
            r = check(cfg, Cm, rng); cnt += 1
            epsall |= set(r['eps'])
            r['kind'] = kind; stats.append(r)
            sl = Fr(r['slack2'])
            if minslack is None or sl < minslack: minslack = sl; best = r
    print('maps checked', cnt, 'time %.1f' % (time.time()-t0))
    print('eps values (product rule sign convention):', epsall)
    print('min slack Theorem 2:', minslack, best)
    import collections
    print('V distribution', collections.Counter(r['V'] for r in stats))
    print('kinds', collections.Counter((r['kind'], r['M'] == 0) for r in stats))
    print('max |d|:', max(abs(r['d']) for r in stats), 'max mult', max(r['mult'] for r in stats))
    print('maps with M>0:', sum(1 for r in stats if r['M'] > 0), ' with E3>0:', sum(1 for r in stats if r['E3'] > 0), ' q=0:', sum(1 for r in stats if r['q']==0))
    print('corner N1-bound: tight corners', sum(r['cs0'] for r in stats), 'of', sum(r['csn'] for r in stats))
    print('|d| distribution', collections.Counter(abs(r['d']) for r in stats))
    json.dump(stats, open('log_test12_seed%d.json' % seed, 'w'))
