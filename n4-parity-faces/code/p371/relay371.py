"""P371: exact integer certificates (min-cost clean packings) of the parity LP, in tile language.
MILP (scipy.optimize.milp): minimise 2*sum(y_r) + sum(u_F + v_F) subject to sum_r y_r * sigma_r * a_rF + u_F - v_F = c_F for every facet F
(c_F = iota on crossing H-facets, 0 otherwise), y_r integer >= 0, u, v >= 0; relations r = (face, cyclically ordered 4-subset of its
cycle, sign sigma).  Weak duality: cost >= parity LP.  Components: relations linked when they share a facet at which their
contributions cancel (non-zero in each, opposite signs).  Roles of a facet inside a relation: H (own tile pair), sing (singleton),
X/Y (shared with the named partner face), n (private non-H facet).
usage: python3 relay371.py OUT.json OUT.log INPUT.json [--holdouts] [--max n]"""
import sys, os, json, itertools, collections
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R

EXAMPLES = []
GUAR = '--guaranteed' in sys.argv
CHT = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'chirotable371.json'))) if '--mixed' in sys.argv else None

def tile_pairs(s, t):
    return [(2*s-1, 2*t), (2*s-1, 2*t+1), (2*s, 2*t), (2*s, 2*t+1)]

def analyse(g):
    N = len(g); k = (N - 2) // 2
    cp = R.crossing_pairs(g)
    Hm = {R.S(*p): (p, R.iota(g, *p)) for p in cp}
    faces = R.parity_faces(k)
    cyc = {f: [R.Qmask_of_edge(R.T_of(*f), e) for e in R.cycle_from_path(g, R.T_of(*f))] for f in faces}
    owners = collections.defaultdict(list)
    for f, c in cyc.items():
        for Q in c:
            owners[Q].append(f)
    def ftype(f):
        a, b = f
        if b - a == 3:
            s = (a + 1) // 2
            return 'W%d/%d' % (sum(p in cp for p in tile_pairs(s, s + 1)), sum(p in cp for p in [(a, a + 2), (a + 2, a + 4)]))
        return 'B%d' % sum(p in cp for p in tile_pairs((a + 1) // 2, b // 2))
    def fname(f):
        a, b = f
        return ('W(%d)' % ((a + 1) // 2)) if b - a == 3 else ('B(%d,%d)' % ((a + 1) // 2, b // 2))
    def role(Q, f):
        if Q in Hm:
            p = Hm[Q][0]
            return 'sing' if len(owners[Q]) == 2 else 'H'
        if len(owners[Q]) == 2:
            other = [x for x in owners[Q] if x != f][0]
            kind = 'X' if other[1] == f[1] else 'Y'
            return '%s~%s' % (kind, fname(other))
        return 'n'
    keys = sorted(owners)
    ix = {Q: i for i, Q in enumerate(keys)}
    rels = []
    for f in faces:
        c = cyc[f]
        for sub in itertools.combinations(range(len(c)), 4):
            for sg in (1, -1):
                rels.append((f, tuple(c[i] for i in sub), sg))
    if GUAR:
        Ecf = {}
        for f in faces:
            T = R.T_of(*f)
            Ecf[f] = {R.Qmask_of_edge(T, e): set(e) for e in R.cycle_from_path(g, T)}
        def kindrole(Q, f):
            f1, f2 = owners[Q]
            if f1[1] == f2[1]:
                return 'X', f == min(f1, f2)
            return 'Y', f == min(f1, f2, key=lambda x: x[1])
        keep = []
        for (f, Qs, sg) in rels:
            Hs = [Q for Q in Qs if Q in Hm]
            if not Hs:
                continue
            coef = {Q: sg * (-1) ** p for p, Q in enumerate(Qs)}
            if any(coef[Q] != Hm[Q][1] for Q in Hs):     # orientation must give +iota on every H-facet
                continue
            Ec = Ecf[f]; ok = True
            for p, Q in enumerate(Qs):
                if Q in Hm or len(owners[Q]) != 2:
                    continue
                nb = [Qs[(p - 1) % 4], Qs[(p + 1) % 4]]
                if any(x in Hm and Ec[x] & Ec[Q] for x in nb):
                    continue
                kQ, lQ = kindrole(Q, f); prop = False
                for Q2 in nb:
                    if Q2 in Hm or len(owners[Q2]) != 2:
                        continue
                    k2, l2 = kindrole(Q2, f)
                    if k2 != kQ or l2 == lQ:
                        continue
                    p2 = Qs.index(Q2); nb2 = [Qs[(p2 - 1) % 4], Qs[(p2 + 1) % 4]]
                    if any(x in Hm and Ec[x] & Ec[Q2] for x in nb2):
                        prop = True
                if not prop and CHT is not None:
                    # mixed propagation: an anchored neighbour Q2 of the other kind, with D_Q * D_Q2 forced by the face's crossing pattern
                    T6 = R.T_of(*f)
                    pat = 0
                    for i4, q4 in enumerate(itertools.combinations(range(6), 4)):
                        if R.crossing(g, tuple(T6[j] for j in q4)):
                            pat |= 1 << i4
                    allowed = CHT.get(str(pat), [])
                    for Q2 in nb:
                        if Q2 in Hm or len(owners[Q2]) != 2:
                            continue
                        k2, l2 = kindrole(Q2, f)
                        if k2 == kQ:
                            continue
                        p2 = Qs.index(Q2); nb2 = [Qs[(p2 - 1) % 4], Qs[(p2 + 1) % 4]]
                        if not any(x in Hm and Ec[x] & Ec[Q2] for x in nb2):
                            continue
                        need = 1 if l2 != lQ else -1
                        if allowed == [need]:
                            prop = True
                if not prop:
                    ok = False; break
            if ok:
                keep.append((f, Qs, sg))
        rels = keep
    nR, nF = len(rels), len(keys)
    rows, cols, vals = [], [], []
    for r, (f, Qs, sg) in enumerate(rels):
        for p, Q in enumerate(Qs):
            rows.append(ix[Q]); cols.append(r); vals.append(sg * (-1) ** p)
    for F in range(nF):
        rows += [F, F]; cols += [nR + F, nR + nF + F]; vals += [1, -1]
    A = coo_matrix((vals, (rows, cols)), shape=(nF, nR + 2 * nF)).tocsr()
    cvec = np.array([Hm[Q][1] if Q in Hm else 0 for Q in keys], dtype=float)
    obj = np.concatenate([2 * np.ones(nR), np.ones(2 * nF)])
    integ = np.concatenate([np.ones(nR), np.zeros(2 * nF)])
    res = milp(obj, constraints=LinearConstraint(A, cvec, cvec), integrality=integ, bounds=Bounds(0, np.inf),
               options={'time_limit': 60})
    if res.status != 0:
        return None
    y = np.round(res.x[:nR]).astype(int); uv = res.x[nR:]
    used = [(rels[r], int(y[r])) for r in range(nR) if y[r] > 0]
    resid = {keys[F]: round(uv[F] - uv[nF + F], 6) for F in range(nF) if abs(uv[F] - uv[nF + F]) > 1e-9}
    # components: link relations that share a facet with opposite contributions
    contrib = collections.defaultdict(list)
    for i, ((f, Qs, sg), w) in enumerate(used):
        for p, Q in enumerate(Qs):
            contrib[Q].append((i, w * sg * (-1) ** p))
    parent = list(range(len(used)))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for Q, lst in contrib.items():
        for (i, ci), (j, cj) in itertools.combinations(lst, 2):
            if ci * cj < 0:
                parent[find(i)] = find(j)
    comps = collections.defaultdict(list)
    for i in range(len(used)):
        comps[find(i)].append(i)
    law = collections.Counter(); lawfail = []
    def D_of(Q):
        f1, f2 = owners[Q]
        if f1[1] == f2[1]:
            b = f1[1]; lower = min(f1, f2)
            return R.sgn(R.det3(g[b - 1], g[b], g[b + 1])), lower, 'X'
        a = f1[0]; lower = min(f1, f2, key=lambda f: f[1])
        return R.sgn(R.det3(g[a - 1], g[a], g[a + 1])), lower, 'Y'
    for (f, Qs, sg), w in used:
        coef = {Q: sg * (-1) ** p for p, Q in enumerate(Qs)}
        Hs = [Q for Q in Qs if Q in Hm]
        if not Hs:
            law['relation without H-facet'] += 1; continue
        rat = {coef[Q] * Hm[Q][1] for Q in Hs}
        if len(rat) != 1:
            law['relation with inconsistent H signs'] += 1; continue
        eps = rat.pop()
        for Q in Qs:
            if Q in Hm or len(owners[Q]) != 2:
                continue
            D, lower, kind = D_of(Q)
            pred = -D if f == lower else D
            ok = eps * coef[Q] == pred
            T = R.T_of(*f); Ec = {R.Qmask_of_edge(T, e): set(e) for e in R.cycle_from_path(g, T)}
            p = Qs.index(Q); nb = [Qs[(p - 1) % 4], Qs[(p + 1) % 4]]
            touch = any(x in Hm and Ec[x] & Ec[Q] for x in nb)
            cls = 'touching H-neighbour' if touch else 'NO touching H-neighbour'
            if not touch:
                # propagation: a relation-neighbour Q2 that is shared, of the same kind, with the face in the opposite role, and that
                # itself has a touching H-neighbour in this relation
                for Q2 in nb:
                    if Q2 in Hm or len(owners[Q2]) != 2:
                        continue
                    D2, lower2, kind2 = D_of(Q2)
                    if kind2 != kind or (f == lower2) == (f == lower):
                        continue
                    p2 = Qs.index(Q2); nb2 = [Qs[(p2 - 1) % 4], Qs[(p2 + 1) % 4]]
                    if any(x in Hm and Ec[x] & Ec[Q2] for x in nb2):
                        cls = 'propagated from same-kind neighbour'
                        break
                if cls == 'NO touching H-neighbour' and CHT is not None:
                    # batch-9 referee fix 4: report mixed-propagated links as their own category (same test as the --guaranteed filter)
                    pat = 0
                    for i4, q4 in enumerate(itertools.combinations(range(6), 4)):
                        if R.crossing(g, tuple(T[j] for j in q4)):
                            pat |= 1 << i4
                    allowed = CHT.get(str(pat), [])
                    for Q2 in nb:
                        if Q2 in Hm or len(owners[Q2]) != 2:
                            continue
                        D2, lower2, kind2 = D_of(Q2)
                        if kind2 == kind:
                            continue
                        p2 = Qs.index(Q2); nb2 = [Qs[(p2 - 1) % 4], Qs[(p2 + 1) % 4]]
                        if not any(x in Hm and Ec[x] & Ec[Q2] for x in nb2):
                            continue
                        need = 1 if (f == lower2) != (f == lower) else -1
                        if allowed == [need]:
                            cls = 'mixed-propagated (chirotable)'
                            break
            law['%s shared, %s face, %s: %s' % (kind, 'lower' if f == lower else 'upper', cls, 'law holds' if ok else 'LAW FAILS')] += 1
            if cls == 'NO touching H-neighbour' and len(EXAMPLES) < 6:
                T = R.T_of(*f); pos = {x: i for i, x in enumerate(T)}
                def nm(x):
                    if x in Hm: return 'H%s[i%+d]' % (Hm[x][0], Hm[x][1])
                    if len(owners[x]) == 2:
                        Dx, lx, kx = D_of(x); return '%s-%s[D%+d]' % (kx, 'low' if f == lx else 'up', Dx)
                    return 'n'
                cyc_s = ' '.join('t%dt%d:%s%s' % (pos[e[0]], pos[e[1]], nm(R.Qmask_of_edge(T, e)), '*' if R.Qmask_of_edge(T, e) in Qs else '')
                                 for e in R.cycle_from_path(g, T))
                EXAMPLES.append('face %s %s; Q=%s; rel coef(cycle order of *)=%s eps=%+d | cycle: %s' % (
                    fname(f), ftype(f), nm(Q), [coef[x] for x in Qs], eps, cyc_s))
    out = []
    for cidx in comps.values():
        parts = []
        for i in cidx:
            (f, Qs, sg), w = used[i]
            parts.append('%s%s[%s]x%d' % (fname(f), ftype(f), ','.join(role(Q, f) for Q in Qs), w))
        out.append(sorted(parts))
    return dict(k=k, cost=round(float(res.fun), 6), resid_abs=round(sum(abs(v) for v in resid.values()), 6),
                nrel=len(used), maxw=int(max([w for _, w in used] or [0])), comps=out, law=dict(law))

if __name__ == '__main__':
    args = sys.argv[1:]
    hold = '--holdouts' in args
    args = [a for a in args if a not in ('--holdouts', '--guaranteed', '--mixed')]
    mx = 10**9
    if '--every' in args:
        i = args.index('--every'); del args[i:i + 2]
    if '--max' in args:
        i = args.index('--max'); mx = int(args[i + 1]); del args[i:i + 2]
    outj, outl, inp = args
    data = json.load(open(inp))
    if hold:
        data = [r for r in data if r['conf'] > r['k'] ** 2 + 1e-9]
    every = 1
    if '--every' in sys.argv:
        every = int(sys.argv[sys.argv.index('--every') + 1])
    data = data[::every][:mx]
    res = []; tal = collections.Counter(); shapes = collections.Counter()
    for r in data:
        g = [tuple(Fr(x) for x in v) for v in r['g']]
        a = analyse(g)
        if a is None:
            tal['milp failed'] += 1; continue
        a['V'] = r['V']; a['par'] = r['all']; res.append(a)
        tal['states'] += 1
        tal['cost == LP'] += abs(a['cost'] - r['all']) < 1e-6
        tal['max weight %d' % a['maxw']] += 1
        for kk, vv in a['law'].items():
            tal['LAW ' + kk] += vv
        for c in a['comps']:
            if len(c) > 1:
                shapes[' + '.join(c)] += 1
    json.dump(res, open(outj, 'w'))
    with open(outl, 'w') as fh:
        fh.write(str(dict(tal)) + '\n')
        fh.write('\n'.join(EXAMPLES) + '\n')
        for sh, n in shapes.most_common(40):
            fh.write('[%d] %s\n' % (n, sh))
    print(open(outl).read()[:6000])
