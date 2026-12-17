# Referee's OWN one-column encoder (batch 42). Written from the definitions in ngon.py / rate.c / Addendum 37 section 2;
# imports nothing from the project's p496 code.
# Points: heptagon 0..6, column points J = 7 < K = 8.  chi is an alternating map on ordered 4-tuples.
# Variable numbering deliberately differs from col9.py: colex order of 4-subsets, 1-based.
import itertools

NPTS = 9
SUBS = sorted(itertools.combinations(range(NPTS), 4), key=lambda S: tuple(reversed(S)))  # colex
VID = {S: i + 1 for i, S in enumerate(SUBS)}
NSIGN = len(SUBS)


def parity(t):
    """sign of the permutation sorting t (0 if repeated entries)"""
    t = list(t)
    if len(set(t)) < len(t):
        return 0
    inv = sum(1 for i in range(len(t)) for j in range(i + 1, len(t)) if t[i] > t[j])
    return -1 if inv % 2 else 1


def L(t):
    """DIMACS literal true iff chi(t) = +1 for the ordered tuple t"""
    p = parity(t)
    assert p != 0
    v = VID[tuple(sorted(t))]
    return v if p > 0 else -v


def chi(sig, t):
    """evaluate chi(ordered tuple t) from sig: dict var->+1/-1"""
    l = L(t)
    return sig[abs(l)] * (1 if l > 0 else -1)


def gp_relations(points=range(NPTS)):
    """yield (six, a, b, x, y, z, w) for every 3-term relation: six-subset, pair a<b, the others x<y<z<w"""
    for six in itertools.combinations(points, 6):
        for a, b in itertools.combinations(six, 2):
            x, y, z, w = [p for p in six if p != a and p != b]
            yield a, b, x, y, z, w


def gp_ok(sig, rel):
    a, b, x, y, z, w = rel
    t1 = chi(sig, (a, b, x, y)) * chi(sig, (a, b, z, w))
    t2 = -chi(sig, (a, b, x, z)) * chi(sig, (a, b, y, w))
    t3 = chi(sig, (a, b, x, w)) * chi(sig, (a, b, y, z))
    return not (t1 == t2 == t3)


def sink_sign(sig, r, Jp=7, Kp=8):
    """Addendum 26 sink of row r, relative to point 0: returns g in {+1,-1} if sink of sign g, else 0"""
    G = (r, r + 1, Jp, Kp)
    g = chi(sig, G)
    for i in range(4):
        H = list(G); H[i] = 0
        if chi(sig, tuple(H)) != -g:
            return 0
    return g


def gain(sig, Jp=7, Kp=8):
    return sum(sink_sign(sig, r, Jp, Kp) for r in range(1, 6))


class Builder:
    def __init__(self):
        self.n = NSIGN
        self.cl = []

    def var(self):
        self.n += 1
        return self.n

    def xnor(self, u, v):
        """new var e <-> (u == v)  (full Tseitin)"""
        e = self.var()
        self.cl += [[-e, -u, v], [-e, u, -v], [e, u, v], [e, -u, -v]]
        return e

    def AND(self, lits):
        """new var e <-> AND(lits)  (full)"""
        e = self.var()
        for l in lits:
            self.cl.append([-e, l])
        self.cl.append([e] + [-l for l in lits])
        return e

    def OR(self, lits):
        e = self.var()
        for l in lits:
            self.cl.append([e, -l])
        self.cl.append([-e] + list(lits))
        return e

    def gp(self, points=range(NPTS)):
        cnt = 0
        for a, b, x, y, z, w in gp_relations(points):
            # term_i = +1  <=>  e_i  (with sign folded in): t1 = [abxy][abzw], t2 = -[abxz][abyw], t3 = [abxw][abyz]
            e1 = self.xnor(L((a, b, x, y)), L((a, b, z, w)))
            e2 = -self.xnor(L((a, b, x, z)), L((a, b, y, w)))
            e3 = self.xnor(L((a, b, x, w)), L((a, b, y, z)))
            self.cl.append([e1, e2, e3])       # not all -1
            self.cl.append([-e1, -e2, -e3])    # not all +1
            cnt += 1
        return cnt

    def sinks(self, Jp=7, Kp=8):
        """returns lists sp[r], sm[r] of vars with sp <-> sink(+), sm <-> sink(-) (full definitions)"""
        sp, sm = [], []
        for r in range(1, 6):
            G = (r, r + 1, Jp, Kp)
            g = L(G)
            reps = []
            for i in range(4):
                H = list(G); H[i] = 0
                reps.append(L(tuple(H)))
            sp.append(self.AND([g] + [-h for h in reps]))
            sm.append(self.AND([-g] + reps))
        return sp, sm

    def class_eq(self, FS, c, pt):
        """var <-> (class of column point pt under FS equals c); bit i of c set iff chi(FS[i] + (pt,)) = +1"""
        lits = []
        for i, T in enumerate(FS):
            l = L(tuple(T) + (pt,))
            lits.append(l if (c >> i) & 1 else -l)
        return self.AND(lits)


def leaf_violation_cnf(cube, phi, FS, P, Q):
    """CNF satisfiable iff some 9-point GP map with heptagon in `cube` (literals in OUR numbering) has
       Q*gain - P + phi(J-class) - phi(K-class) >= 1.  phi: dict class -> value (>0), others 0."""
    B = Builder()
    B.gp()
    for l in cube:
        B.cl.append([l])
    sp, sm = B.sinks()
    vals = sorted(set(phi.values()) | {0})
    # exact value indicators for phi(J) and phi(K)
    def phi_ind(pt):
        eqs = {c: B.class_eq(FS, c, pt) for c in phi}
        ind = {}
        for a in vals:
            if a == 0:
                ind[0] = B.AND([-e for e in eqs.values()]) if eqs else None
            else:
                ind[a] = B.OR([eqs[c] for c in phi if phi[c] == a])
        return ind
    IJ = phi_ind(7); IK = phi_ind(8)
    # e_r >= p_r literals: p=+1 -> sp[r]; p=0 -> not sm[r]; p=-1 -> true
    sel = []
    pats = list(itertools.product((-1, 0, 1), repeat=5))
    for a in vals:
        for b in vals:
            need = P + 1 - a + b          # need Q*gain >= need
            for p in pats:
                if Q * sum(p) < need:
                    continue
                # keep only minimal patterns: lowering any entry would break the bound
                if any(p[i] > -1 and Q * (sum(p) - 1) >= need for i in range(5)):
                    continue
                s = B.var(); sel.append(s)
                if IJ[a] is not None: B.cl.append([-s, IJ[a]])
                if IK[b] is not None: B.cl.append([-s, IK[b]])
                for r in range(5):
                    if p[r] == 1: B.cl.append([-s, sp[r]])
                    elif p[r] == 0: B.cl.append([-s, -sm[r]])
    B.cl.append(sel)
    return B


def write_cnf(B, fn):
    with open(fn, 'w') as f:
        f.write(f"p cnf {B.n} {len(B.cl)}\n")
        for c in B.cl:
            f.write(' '.join(map(str, c)) + ' 0\n')
