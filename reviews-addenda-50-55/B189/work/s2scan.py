# Reader A, own program: exact scan of degree-5 edges (ROUTE-A section 2, Lemmas 2.1, 2.2 and the exception count).
import itertools, re, sys, glob, os, json
from fractions import Fraction
from math import lcm
from collections import Counter, defaultdict

def det(M):
    # Bareiss fraction-free determinant, exact integers
    M = [row[:] for row in M]
    n = len(M); sign = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]; sign = -sign; break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]

def sgn(x):
    return (x > 0) - (x < 0)

def perm_parity(seq):
    s = 1
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                s = -s
    return s

class Shape:
    def __init__(self, pts):
        self.P = pts; V = self.V = len(pts)
        self.chi5 = {}
        for c in itertools.combinations(range(V), 5):
            d = sgn(det([list(pts[i]) + [1] for i in c]))
            if d == 0:
                raise ValueError('not in general position')
            self.chi5[c] = d
    def chi(self, seq):
        s = tuple(sorted(seq))
        return self.chi5[s] * perm_parity(list(seq))
    def side(self, T, e):
        # orientation of T + e with T in given order and e last
        return self.chi(tuple(T) + (e,))
    def facets_of(self, subset):
        subset = sorted(subset); F = []
        for T in itertools.combinations(subset, 4):
            others = [e for e in subset if e not in T]
            s = {self.side(T, e) for e in others}
            if len(s) == 1:
                F.append(T)
        return F

def load_int_rows(path, ncols_point=4):
    rows = []
    for line in open(path):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        nums = [int(x) for x in line.split()]
        rows.append(tuple(nums[:ncols_point]))
    return rows

def load_n12s(path):
    shapes = []
    for line in open(path):
        line = line.strip()
        if not line:
            continue
        ident, rest = line.split(':', 1)
        pts = json.loads(re.sub(r'(-?\d+)/(\d+)', r'"\1/\2"', rest))
        pts = [[Fraction(x) if isinstance(x, str) else Fraction(x) for x in p] for p in pts]
        L = 1
        for p in pts:
            for x in p:
                L = lcm(L, x.denominator)
        shapes.append((ident.strip(), [tuple(int(x * L) for x in p) for p in pts]))
    return shapes

def analyse(name, pts, out):
    S = Shape(pts); V = S.V
    F = S.facets_of(range(V))
    Fset = set(F)
    edges = Counter()
    for T in F:
        for e in itertools.combinations(T, 2):
            edges[e] += 1
    M = V * (V - 1) // 2 - len(edges)
    res = dict(name=name, V=V, F=len(F), M=M, deg5=0, exc=0, rows=[])
    if len(F) != len(edges) - V:
        res['euler_fail'] = True
    hullcache = {}
    def hull(excl):
        key = tuple(sorted(excl))
        if key not in hullcache:
            hullcache[key] = set(S.facets_of([i for i in range(V) if i not in excl]))
        return hullcache[key]
    for (v, u), k in edges.items():
        if k != 5:
            continue
        res['deg5'] += 1
        link = sorted({x for T in F if v in T and u in T for x in T if x not in (v, u)})
        assert len(link) == 5
        Hf = hull((v, u))
        W = [T for T in Hf if S.side(T, v) != S.side(T, [e for e in range(V) if e not in T and e not in (v, u)][0])
             and S.side(T, u) != S.side(T, [e for e in range(V) if e not in T and e not in (v, u)][0])]
        # fans: hole tetrahedra at v containing u, and at u containing v
        Fv = [T for T in hull((v,)) if T not in Fset and u in T]
        Fu = [T for T in hull((u,)) if T not in Fset and v in T]
        rec = dict(edge=(v, u), W=W, nfan=(len(Fv), len(Fu)))
        ok = (len(W) == 2 and len(set(W[0]) & set(W[1])) == 3 and set(W[0]) | set(W[1]) == set(link))
        rec['W_ok'] = ok
        if not ok:
            res['rows'].append(rec); continue
        tri = sorted(set(W[0]) & set(W[1]))
        a = (set(W[0]) - set(tri)).pop(); b = (set(W[1]) - set(tri)).pop()
        # fan structure: D_v(u) a fan from one corner c_v, D_u(v) from c_u; check c_v, c_u in tri and neighbours
        def fan_centre(fan, other):
            tris = [tuple(x for x in T if x != other) for T in fan]
            cnt = Counter(x for t in tris for x in t)
            cs = [x for x in cnt if cnt[x] == 3]
            return cs[0] if len(cs) == 1 else None
        cv = fan_centre(Fv, u); cu = fan_centre(Fu, v)
        rec['fan_centres_in_tri'] = (cv in tri and cu in tri and cv != cu)
        X = link
        def radon(six):
            six = sorted(six)
            return {s: ((-1) ** i) * S.chi(tuple(t for t in six if t != s)) for i, s in enumerate(six)}
        def part(z):
            r = radon(X + [z])
            return tuple(sorted(x for x in X if r[x] == r[z]))
        rec['p_v'] = part(v); rec['p_u'] = part(u)
        types = Counter(); ptypes_ok = True
        for z in range(V):
            if z in X or z in (v, u):
                continue
            p = part(z)
            if not (len(p) == 2 and set(p) <= set(tri)):
                ptypes_ok = False
            types[p] += 1
        n = [types[tuple(sorted(e))] for e in itertools.combinations(tri, 2)]
        # true level of X
        levels = {}
        for i in X:
            T = tuple(x for x in X if x != i)
            si = S.side(T, i)
            levels[i] = sum(1 for j in range(V) if j not in T and S.side(T, j) == si)
        lev = min(levels.values())
        rec.update(tri=tri, ab=(a, b), n=n, level=lev, levels_by_i=levels, ptypes_ok=ptypes_ok,
                   pv_ok=(set(rec['p_v']) == {a, b} and set(rec['p_u']) == {a, b}),
                   formula_ok=(lev == 3 + min(n)),
                   lemma22_ok=all(levels[i] == 3 + types[tuple(sorted(set(tri) - {i}))] for i in tri) and
                              all(levels[i] == 1 + (V - 7) for i in (a, b)))
        if min(n) > 0:
            res['exc'] += 1
        res['rows'].append(rec)
    out.append(res)
    return res

if __name__ == '__main__':
    D = '/home/claude/round-15/reader-a/data'
    out = []
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    files = []
    if which in ('all', 'records'):
        for f in sorted(glob.glob(D + '/*.txt')):
            b = os.path.basename(f)
            if b == 'n12s.txt' or '_with_map' in b:
                continue
            files.append((b, load_int_rows(f)))
    if which in ('all', 'n12s'):
        files += load_n12s(D + '/n12s.txt')
    for name, pts in files:
        r = analyse(name, pts, out)
        bad = [x for x in r['rows'] if not (x.get('W_ok') and x.get('ptypes_ok') and x.get('pv_ok') and x.get('lemma22_ok')
                                             and x.get('fan_centres_in_tri'))]
        fbad = [x for x in r['rows'] if x.get('W_ok') and not x.get('formula_ok')]
        excs = [(tuple(x['n']), x['level']) for x in r['rows'] if x.get('W_ok') and min(x['n']) > 0]
        print(f"{name:12s} V={r['V']:2d} F={r['F']:3d} M={r['M']} deg5={r['deg5']:3d} exc={r['exc']:2d} "
              f"lemma_fail={len(bad)} formula_fail={len(fbad)} {'EXC ' + str(excs) if excs else ''}"
              + (" " + str([(x['n'], x['level'], x['levels_by_i']) for x in fbad]) if fbad else ''), flush=True)
    import pickle
    pickle.dump(out, open('/home/claude/round-15/reader-a/work/s2out_%s.pkl' % which, 'wb'))
