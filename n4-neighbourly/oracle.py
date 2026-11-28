"""Is degree d possible on a simplicial 3-sphere K?  Chirotope SAT relaxation; UNSAT is a proof that it is not.

Variables: the signs chi(S) of the 4x4 minors of a vertex map C (one per 4-subset S of the vertices).
Clauses:   (GP) for every pair s and four further vertices a<b<c<d, the three terms of the Grassmann-Pluecker relation
                [s a b][s c d] - [s a c][s b d] + [s a d][s b c] = 0  are not all of one sign;
           (M4) for every vertex v:  M_4(v) = d, where M_4(v) is the signed number of facets G not containing v such
                that all four coordinates of C_v in the basis C_G are negative (README, Lemma 2: M_4(v) = deg).
Every real generic vertex map of degree d satisfies all clauses.  A fresh solver is used for every sphere.
Requires python-sat (pip install python-sat).  usage as a module:  possible(V, facets, d) -> True / False
"""
import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def perm_sign(t):
    s = 1
    for i in range(len(t)):
        for j in range(i):
            if t[j] > t[i]: s = -s
    return s

def orient(facets):
    """coherent orientation o_G = +-1, +1 on the first facet"""
    idx = {}
    for a, t in enumerate(facets):
        for i in range(4): idx.setdefault(t[:i] + t[i + 1:], []).append((a, i))
    assert all(len(v) == 2 for v in idx.values()), "not a closed pseudomanifold"
    o = {0: 1}; stack = [0]
    while stack:
        a = stack.pop(); t = facets[a]
        for i in range(4):
            for b, j in idx[t[:i] + t[i + 1:]]:
                if b == a: continue
                val = -o[a] * (-1) ** i * (-1) ** j
                if b in o: assert o[b] == val, "not orientable"
                else: o[b] = val; stack.append(b)
    assert len(o) == len(facets), "not connected"
    return [o[a] for a in range(len(facets))]

_GP = {}
def gp_clauses(V):
    if V in _GP: return _GP[V]
    var = {S: i + 1 for i, S in enumerate(itertools.combinations(range(V), 4))}
    chi = lambda t: var[tuple(sorted(t))] * perm_sign(t)
    cl = []
    for s in itertools.combinations(range(V), 2):
        rest = [x for x in range(V) if x not in s]
        for a, b, c, d in itertools.combinations(rest, 4):
            L = [chi(s + (a, b)), chi(s + (c, d)), chi(s + (a, c)), chi(s + (b, d)), chi(s + (a, d)), chi(s + (b, c))]
            for bits in itertools.product((0, 1), repeat=6):
                t1 = 1 if bits[0] == bits[1] else -1
                t2 = -(1 if bits[2] == bits[3] else -1)
                t3 = 1 if bits[4] == bits[5] else -1
                if t1 == t2 == t3: cl.append([(-l if bt else l) for l, bt in zip(L, bits)])
    _GP[V] = (cl, var)
    return _GP[V]

def possible(V, facets, d):
    facets = [tuple(sorted(f)) for f in facets]
    gp, var = gp_clauses(V); eps = orient(facets)
    top = [len(var)]; cl = []
    chi = lambda t: var[tuple(sorted(t))] * perm_sign(t)
    def new(): top[0] += 1; return top[0]
    def AND(L):
        y = new(); cl.extend([[-y, l] for l in L]); cl.append([y] + [-l for l in L]); return y
    def xnor(a, b):
        y = new(); cl.extend([[-y, a, -b], [-y, -a, b], [y, a, b], [y, -a, -b]]); return y
    for v in range(V):
        plus, minus = [], []
        for G, e in zip(facets, eps):
            if v in G: continue
            sG = chi(G) * e                                    # literal: s_G = +1
            neg = []                                           # coordinate i of C_v in basis G is negative
            for i in range(4):
                H = list(G); H[i] = v
                neg.append(-xnor(chi(tuple(H)), chi(G)))
            allneg = AND(neg)
            plus.append(AND([sG, allneg])); minus.append(AND([-sG, allneg]))
        lits = plus + [-m for m in minus]; b = d + len(minus)   # #plus - #minus = d
        if b < 0 or b > len(lits): return False
        c = CardEnc.equals(lits=lits, bound=b, top_id=top[0], encoding=EncType.seqcounter)
        cl.extend(c.clauses); top[0] = max(top[0], c.nv)
    with Cadical153(bootstrap_with=gp) as S:
        S.append_formula(cl)
        return S.solve()

def max_possible(V, facets):
    """largest d with possible(d); by the interval lemma (README, Lemma 3) no generic map has |deg| larger than this"""
    d = 0
    while possible(V, facets, d + 1): d += 1
    return d
