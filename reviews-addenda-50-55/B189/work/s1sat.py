# Reader A, own program: sign systems for the degree-5 edge configuration of ROUTE-A section 1.
# Elements: v, u, 1..5. Unknowns: chi on all 5-sets (point orientations, rank-5 chirotope),
# phi on all 4-sets (vector determinants, rank-4 chirotope). Uniform chirotopes <=> all 3-term GP relations.
# Uniform rank-4 and rank-5 oriented matroids on 7 elements are all realisable (duals of rank 3 / rank 2),
# so SAT/UNSAT here is the real answer for 7 points + 7 vectors.
import itertools, sys
from pysat.solvers import Glucose4

E = ['v', 'u', '1', '2', '3', '4', '5']
POS = {e: i for i, e in enumerate(E)}

def perm_sign(seq):
    idx = [POS[x] for x in seq]
    s = 1
    for i in range(len(idx)):
        for j in range(i + 1, len(idx)):
            if idx[i] > idx[j]:
                s = -s
    return s

VAR = {}
def var(key):
    if key not in VAR:
        VAR[key] = len(VAR) + 1
    return VAR[key]

for c in itertools.combinations(E, 4):
    var(('phi',) + c)
for c in itertools.combinations(E, 5):
    var(('chi',) + c)

def srt(seq):
    return tuple(sorted(seq, key=lambda x: POS[x]))

# a "signed literal": (var id, sign) meaning value = sign * x[var], x in {+1,-1}
def phi(*seq):
    assert len(set(seq)) == 4
    return (VAR[('phi',) + srt(seq)], perm_sign(seq))

def chi(*seq):
    assert len(set(seq)) == 5
    return (VAR[('chi',) + srt(seq)], perm_sign(seq))

class Model:
    def __init__(self):
        self.clauses = []
    def add(self, lits, pred):
        """lits: list of signed literals; pred(values) -> bool. Forbid every assignment of the vars failing pred."""
        vs = sorted(set(l[0] for l in lits))
        for bits in itertools.product([1, -1], repeat=len(vs)):
            x = dict(zip(vs, bits))
            vals = [l[1] * x[l[0]] for l in lits]
            if not pred(vals):
                # clause: not (this assignment)
                self.clauses.append([(-v if x[v] == 1 else v) for v in vs])

def lam(S):
    """lambda_{s_i} = (-1)^i chi(S) phi(S - s_i); returns list of (factor list, constant) per element of S."""
    out = {}
    for i, s in enumerate(S):
        rest = [t for t in S if t != s]
        out[s] = ((-1) ** i, [chi(*S), phi(*rest)])
    return out

def lam_lits(S):
    L = lam(S)
    lits = [chi(*S)] + [phi(*[t for t in S if t != s]) for s in S]
    def values(vals):
        c = vals[0]
        return {s: ((-1) ** i) * c * vals[1 + i] for i, s in enumerate(S)}
    return lits, values

def gp_rank(model, rank, kind):
    k = rank - 2
    for A in itertools.combinations(E, k):
        rest = [e for e in E if e not in A]
        for b in itertools.combinations(rest, 4):
            b1, b2, b3, b4 = b
            f = phi if kind == 'phi' else chi
            lits = [f(*A, b1, b2), f(*A, b3, b4), f(*A, b1, b3), f(*A, b2, b4), f(*A, b1, b4), f(*A, b2, b3)]
            def pred(v):
                t = [v[0] * v[1], -v[2] * v[3], v[4] * v[5]]
                return not (all(x == 1 for x in t) or all(x == -1 for x in t))
            model.add(lits, pred)

def gp_single(model, P, R, a, b, c, d):
    lits = [phi(P, R, a, b), phi(P, R, c, d), phi(P, R, a, c), phi(P, R, b, d), phi(P, R, a, d), phi(P, R, b, c)]
    def pred(v):
        t = [v[0] * v[1], -v[2] * v[3], v[4] * v[5]]
        return not (all(x == 1 for x in t) or all(x == -1 for x in t))
    model.add(lits, pred)

def product_rule(model, S):
    lits, values = lam_lits(S)
    model.add(lits, lambda v: sum(1 for x in values(v).values() if x == 1) % 2 == 1)

def pattern(model, w, T):
    """pair (w, T): pattern (5) all positive, or (1) exactly one positive and it is at a corner of T."""
    S = (w,) + tuple(T)
    lits, values = lam_lits(S)
    def pred(v):
        L = values(v)
        pos = [s for s in S if L[s] == 1]
        return len(pos) == 5 or (len(pos) == 1 and pos[0] != w)
    model.add(lits, pred)

def same_side(model, T, a, b, same=True):
    """chi(T + a) vs chi(T + b) with the same order of T: equal iff a, b on the same side of plane T."""
    lits = [chi(*T, a), chi(*T, b)]
    model.add(lits, lambda v: (v[0] == v[1]) == same)

RING = [('1', '2'), ('2', '3'), ('3', '4'), ('4', '5'), ('5', '1')]
FAN_V = [('1', '2', '3'), ('1', '3', '4'), ('1', '4', '5')]   # D_v(u): hole tetrahedra u+xyz at v
FAN_U = [('2', '3', '4'), ('2', '4', '5'), ('1', '2', '5')]   # D_u(v): hole tetrahedra v+xyz at u
LINK = ['1', '2', '3', '4', '5']

def build(opts):
    m = Model()
    if opts.get('gp_phi', True):
        gp_rank(m, 4, 'phi')
    if opts.get('gp_chi', True):
        gp_rank(m, 5, 'chi')
    for sel in opts.get('gp_phi_single', []):
        gp_single(m, *sel)
    if opts.get('ring', True):
        for (i, j) in RING:
            others = [e for e in LINK if e not in (i, j)]
            if opts.get('ring_facet', True):
                for e in others[1:]:
                    same_side(m, ('v', 'u', i, j), others[0], e, True)
            # ring tetrahedron positive: lambda_e of (v,u,i,j,e) = +
            S = ('v', 'u', i, j, others[0])
            lits, values = lam_lits(S)
            m.add(lits, lambda v, S=S: values(v)[S[4]] == 1)
    for k, xyz in enumerate(FAN_V):
        if k not in opts.get('drop_fan_v', []):
            pattern(m, 'v', ('u',) + xyz)
    for k, xyz in enumerate(FAN_U):
        if k not in opts.get('drop_fan_u', []):
            pattern(m, 'u', ('v',) + xyz)
    if opts.get('lev2_v', True):
        same_side(m, ('1', '2', '3', '4'), 'v', '5', False)
        same_side(m, ('1', '2', '4', '5'), 'v', '3', False)
        product_rule(m, ('v', '1', '2', '3', '4'))
        product_rule(m, ('v', '1', '2', '4', '5'))
    if opts.get('lev2_u', False):
        same_side(m, ('1', '2', '3', '4'), 'u', '5', False)
        same_side(m, ('1', '2', '4', '5'), 'u', '3', False)
        product_rule(m, ('u', '1', '2', '3', '4'))
        product_rule(m, ('u', '1', '2', '4', '5'))
    if opts.get('geom', False):
        # extra true geometry: the fans are hole tetrahedra (facets of conv(P - w), w beyond), W seen from u too,
        # every 6-set splits 3-3 (all edges) -- not needed by the claim, used only as a stronger model.
        for xyz in FAN_V:
            T = ('u',) + xyz
            rest = [e for e in E if e not in T and e != 'v']
            for e in rest[1:]:
                same_side(m, T, rest[0], e, True)
            same_side(m, T, rest[0], 'v', False)
        for xyz in FAN_U:
            T = ('v',) + xyz
            rest = [e for e in E if e not in T and e != 'u']
            for e in rest[1:]:
                same_side(m, T, rest[0], e, True)
            same_side(m, T, rest[0], 'u', False)
        same_side(m, ('1', '2', '3', '4'), 'u', '5', False)
        same_side(m, ('1', '2', '4', '5'), 'u', '3', False)
    if opts.get('link', True):
        product_rule(m, tuple(LINK))
    return m

def solve(opts, count=False, limit=10 ** 6):
    m = build(opts)
    s = Glucose4(bootstrap_with=m.clauses)
    if not count:
        r = s.solve()
        model = s.get_model() if r else None
        s.delete()
        return r, model
    n = 0
    phivars = [VAR[k] for k in VAR if k[0] == 'phi']
    while s.solve() and n < limit:
        mod = s.get_model()
        n += 1
        s.add_clause([-l for l in mod])  # block full assignment
    s.delete()
    return n

if __name__ == '__main__':
    base = {}
    print('full list (GP phi, GP chi, ring facets+positive, 6 patterns, level 2 at v, link five):', solve(base)[0])
    print('  + geometry extras + level 2 at u:', solve(dict(geom=True, lev2_u=True))[0])
    print('drop link five rule:', solve(dict(link=False))[0])
    print('drop level 2 at v:', solve(dict(lev2_v=False))[0])
    print('drop level 2 at v, use level 2 at u:', solve(dict(lev2_v=False, lev2_u=True))[0])
    for k in range(3):
        print('drop fan_v pattern', FAN_V[k], solve(dict(drop_fan_v=[k]))[0])
    for k in range(3):
        print('drop fan_u pattern', FAN_U[k], solve(dict(drop_fan_u=[k]))[0])
    print('drop ring entirely:', solve(dict(ring=False))[0])
    print('drop ring facet (keep ring positive):', solve(dict(ring_facet=False))[0])
    print('drop GP for chi:', solve(dict(gp_chi=False))[0])
    three = [('1', '4', 'v', '2', '3', '5'), ('2', '5', 'u', '1', '3', '4'), ('2', '3', 'u', '1', '4', '5')]
    print('only the three GP rules of (d) for phi, no other phi GP:', solve(dict(gp_phi=False, gp_phi_single=three))[0])
    for k in range(3):
        sel = [t for i, t in enumerate(three) if i != k]
        print('  only two of them (drop', three[k][:2], '):', solve(dict(gp_phi=False, gp_phi_single=sel))[0])
