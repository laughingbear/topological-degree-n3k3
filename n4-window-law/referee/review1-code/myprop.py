"""Referee's own propagation engine, written from README_REVIEW.md section 0 only.

chi: sign on sorted 4-sets, extended to ordered tuples by the permutation sign.
Vertices 0..R+1 rows side; column vertices c_k = R+2+k.
Cell (r,k) = (r, r+1, c_k, c_{k+1}).  + sink: chi(cell)=+1 and the four 0-replacements = -1.  - sink: all five opposite.
Three-term relation sigma=(s,t), a<b<c<d: chi(s,t,a,b)chi(s,t,c,d), -chi(s,t,a,c)chi(s,t,b,d), chi(s,t,a,d)chi(s,t,b,c) not all equal.
System "F_R + two sets" for a window of K columns (column pairs (c,c+1), c = c_0..c_{K-1}): relations of every 6-subset of
{0..R} u {c,c+1} and of {0,1,R,R+1,c,c+1}, {0,R-1,R,R+1,c,c+1}.
"""
import itertools

def psign(t):
    inv = 0
    for a in range(4):
        for b in range(a + 1, 4):
            if t[a] > t[b]:
                inv += 1
    return -1 if inv & 1 else 1

class Contra(Exception):
    pass

class State:
    __slots__ = ("val",)
    def __init__(self):
        self.val = {}
    def copy(self):
        s = State(); s.val = dict(self.val); return s
    def get(self, t):
        if len(set(t)) < 4:
            return 0  # repeated entry: chi = 0 (should never be queried)
        k = tuple(sorted(t))
        v = self.val.get(k)
        return None if v is None else v * psign(t)
    def set(self, t, s):
        """returns True if newly assigned; raises Contra on conflict"""
        assert s in (1, -1) and len(set(t)) == 4
        k = tuple(sorted(t)); s = s * psign(t)
        old = self.val.get(k)
        if old is None:
            self.val[k] = s; return True
        if old != s:
            raise Contra(("conflict", k))
        return False

def cell_tuples(R, r, k):
    c = R + 2 + k
    G = (r, r + 1, c, c + 1)
    subs = [G[:p] + (0,) + G[p + 1:] for p in range(4)]
    return G, subs

def in_system(R, K, six):
    """is the 6-set `six` one of the label sets of F_R + two sets for a K-column window?"""
    six = frozenset(six)
    if len(six) != 6:
        return False
    rows = set(range(R + 1))
    for k in range(K):
        c = R + 2 + k
        if six <= rows | {c, c + 1}:
            return True
        if six == frozenset({0, 1, R, R + 1, c, c + 1}) or six == frozenset({0, R - 1, R, R + 1, c, c + 1}):
            return True
    return False

def relation_terms(sig, rest):
    s, t = sig; a, b, c, d = rest
    return [((s, t, a, b), (s, t, c, d), 1), ((s, t, a, c), (s, t, b, d), -1), ((s, t, a, d), (s, t, b, c), 1)]

def propagate_relation(st, sig, rest):
    """one pass on one three-term relation. returns True if something new was assigned."""
    T = relation_terms(sig, rest)
    vals = []
    for x, y, k in T:
        vx, vy = st.get(x), st.get(y)
        vals.append((vx, vy, k, None if vx is None or vy is None else vx * vy * k))
    known = [v[3] for v in vals if v[3] is not None]
    if len(known) == 3:
        if known[0] == known[1] == known[2]:
            raise Contra(("relation all equal", sig, rest))
        return False
    if len(known) == 2 and known[0] == known[1]:
        n = [i for i in range(3) if vals[i][3] is None][0]
        vx, vy, k, _ = vals[n]
        if (vx is None) == (vy is None):
            return False
        want = -known[0]  # the open term must be opposite
        x, y = T[n][0], T[n][1]
        if vx is None:
            return st.set(x, want * k * vy)
        return st.set(y, want * k * vx)
    return False

def propagate_clause(st, lits):
    """lits: list of (tuple, sign); disjunction. returns True if a new unit was assigned."""
    unknown = []
    for t, s in lits:
        v = st.get(t)
        if v == s:
            return False
        if v is None:
            unknown.append((t, s))
    if not unknown:
        raise Contra(("clause falsified", lits))
    if len(unknown) == 1:
        return st.set(*unknown[0])
    return False

def fixpoint(st, relations, clauses):
    """run to fixpoint; returns True if a contradiction is reached, False if the fixpoint is consistent"""
    try:
        changed = True
        while changed:
            changed = False
            for sig, rest in relations:
                if propagate_relation(st, sig, rest):
                    changed = True
            for cl in clauses:
                if propagate_clause(st, cl):
                    changed = True
    except Contra:
        return True
    return False

def sink_units(R, r, k, sign):
    G, subs = cell_tuples(R, r, k)
    return [(G, sign)] + [(x, -sign) for x in subs]

def not_sink_clause(R, r, k, sign):
    """clause 'cell (r,k) is not a `sign` sink'"""
    G, subs = cell_tuples(R, r, k)
    return [(G, -sign)] + [(x, sign) for x in subs]

def full_pattern(R, g):
    """+ sink rows of a full column with gap index g: 1,3,..,2g-1, 2g+2,..,2j"""
    j = R // 2
    return frozenset([2 * t + 1 for t in range(g)] + [2 * t for t in range(g + 1, j + 1)])

def all_relations(R, K):
    """every three-term relation of the system (sigma, rest) with rest sorted; deduplicated"""
    rows = list(range(R + 1)); out = set()
    sixes = set()
    for k in range(K):
        c = R + 2 + k
        for five in itertools.combinations(rows, 4):
            sixes.add(frozenset(five + (c, c + 1)))
        for six in itertools.combinations(rows, 6):
            sixes.add(frozenset(six))
        # 5 rows + one column vertex
        for five in itertools.combinations(rows, 5):
            sixes.add(frozenset(five + (c,))); sixes.add(frozenset(five + (c + 1,)))
        sixes.add(frozenset({0, 1, R, R + 1, c, c + 1})); sixes.add(frozenset({0, R - 1, R, R + 1, c, c + 1}))
    for six in sixes:
        six = sorted(six)
        for sig in itertools.combinations(six, 2):
            rest = tuple(x for x in six if x not in sig)
            out.add((sig, rest))
    return sorted(out)
