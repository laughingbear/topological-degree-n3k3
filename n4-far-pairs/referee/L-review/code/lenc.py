
# lenc.py -- referee's own encoder, written from CLAIMS section 0 (no code from the zip).
# Sign functions on 4-subsets, (R), GP, twists, fan slot values; SAT clauses + a plain evaluator.
import itertools
from pysat.card import CardEnc, EncType

def inv_sign(T):
    """sign of the permutation sorting T by label"""
    k = sum(1 for a in range(len(T)) for b in range(a + 1, len(T)) if T[a] > T[b])
    return -1 if k & 1 else 1

def facet_tuple(V, e1, e2):
    """ordered facet (i,i+1,j,j+1), i<j, for the two edges starting at e1 and e2 (labels mod V)"""
    i, j = min(e1, e2), max(e1, e2)
    return (i, (i + 1) % V, j, (j + 1) % V)

def slot_tuples(V, u, j):
    """facet tuple g on {u-1,u,j,j+1} and the three substituted tuples (g[t] -> u+1 for g[t] != u)"""
    g = facet_tuple(V, (u - 1) % V, j % V)
    assert len(set(g)) == 4 and u in g
    q = (u + 1) % V
    assert q not in g
    subs = [tuple(q if p == g[t] else p for p in g) for t in range(4) if g[t] != u]
    return g, subs

def slots_of(V, u):
    return [(u + d) % V for d in range(2, V - 2)]        # j = u+2 .. u-3

# ---------- evaluator on explicit sign functions (dict or callable on sorted 4-tuples) ----------
def chi_val(chi, T, N=()):
    s = inv_sign(T) * (-1) ** sum(1 for t in T if t in N)
    S = tuple(sorted(T))
    return s * (chi(S) if callable(chi) else chi[S])

def slot_value(chi, V, u, j, N=()):
    g, subs = slot_tuples(V, u, j)
    lg = chi_val(chi, g, N); sv = [chi_val(chi, s, N) for s in subs]
    if lg == 1 and all(s == -1 for s in sv): return 1
    if lg == -1 and all(s == 1 for s in sv): return -1
    return 0

def fan_weight(chi, V, u, N=()):
    return sum(slot_value(chi, V, u, j, N) for j in slots_of(V, u))

def ordering_sum(chi, V, order):
    return sum(fan_weight(chi, V, order[i], order[:i]) for i in range(len(order)))

def check_R(chi, Q):
    Q = sorted(Q); s = [(-1) ** i * chi_val(chi, tuple(q for q in Q if q != Q[i])) for i in range(5)]
    return not (all(x == 1 for x in s) or all(x == -1 for x in s))

def check_GP(chi, six):
    six = sorted(six)
    for s in itertools.combinations(six, 2):
        a, b, c, d = [p for p in six if p not in s]
        t = (chi_val(chi, s + (a, b)) * chi_val(chi, s + (c, d)), -chi_val(chi, s + (a, c)) * chi_val(chi, s + (b, d)),
             chi_val(chi, s + (a, d)) * chi_val(chi, s + (b, c)))
        if t[0] == t[1] == t[2]: return False
    return True

# ---------- SAT encoder ----------
class LEnc:
    def __init__(self, V, pts=None):
        self.V = V; self.pts = sorted(range(V) if pts is None else pts)
        self.var = {S: i + 1 for i, S in enumerate(itertools.combinations(self.pts, 4))}
        self.nb = len(self.var); self.n = self.nb; self.cl = []; self._slot = {}
    def new(self):
        self.n += 1; return self.n
    def lit(self, T, N=()):
        return self.var[tuple(sorted(T))] * inv_sign(T) * (-1) ** sum(1 for t in T if t in N)
    def add_R(self, Q):
        Q = sorted(Q); L = [(-1) ** i * self.var[tuple(q for q in Q if q != Q[i])] for i in range(5)]
        self.cl.append(L); self.cl.append([-l for l in L])
    def add_GP(self, six):
        six = tuple(sorted(six))
        for s in itertools.combinations(six, 2):
            a, b, c, d = [p for p in six if p not in s]
            terms = [(self.lit(s + (a, b)), self.lit(s + (c, d)), 1), (self.lit(s + (a, c)), self.lit(s + (b, d)), -1),
                     (self.lit(s + (a, d)), self.lit(s + (b, c)), 1)]
            for e in (1, -1):                       # forbid: all three numbers equal e
                for f in itertools.product((1, -1), repeat=3):
                    bad = []                        # an assignment with coef*l1*l2 == e for each term
                    for (l1, l2, coef), f1 in zip(terms, f):
                        f2 = e * coef * f1          # value of l2 so that coef*f1*f2 == e
                        bad += [(l1, f1), (l2, f2)]
                    self.cl.append([-l if v == 1 else l for l, v in bad])
    def slot(self, u, j, N=()):
        """(p, m): p <-> slot value +1, m <-> slot value -1 in chi^N"""
        key = (u, j, tuple(sorted(N)))
        if key in self._slot: return self._slot[key]
        g, subs = slot_tuples(self.V, u, j)
        lg = self.lit(g, N); sv = [self.lit(s, N) for s in subs]
        p = self.new(); m = self.new()
        self.cl.append([-p, lg]); self.cl += [[-p, -s] for s in sv]; self.cl.append([p, -lg] + sv)
        self.cl.append([-m, -lg]); self.cl += [[-m, s] for s in sv]; self.cl.append([m, lg] + [-s for s in sv])
        self._slot[key] = (p, m); return p, m
    def at_least(self, slotlist, T, enc=EncType.seqcounter):
        """sum of slot values over slotlist (list of (u,j,N)) >= T"""
        lits = []
        for (u, j, N) in slotlist:
            p, m = self.slot(u, j, N); lits += [p, -m]
        bound = T + len(slotlist)
        if bound <= 0: return
        if bound > len(lits): self.cl.append([]); return
        cnf = CardEnc.atleast(lits=lits, bound=bound, top_id=self.n, encoding=enc)
        self.n = max(self.n, cnf.nv); self.cl += cnf.clauses
    def model_chi(self, model):
        pos = set(l for l in model if l > 0)
        return {S: (1 if v in pos else -1) for S, v in self.var.items()}

def window(V, y, r):          # pair {y, y+1}: points y-r .. y+1+r
    return [(y + d) % V for d in range(-r, r + 2)]

def cross_slots(V, y, z, r, winA=None, winB=None):
    """the (u, j, N) triples of CROSS for pairs {y,y+1}, {z,z+1} with windows of radius r"""
    A = (y, (y + 1) % V); B = (z, (z + 1) % V)
    wA = set(winA or window(V, y, r)); wB = set(winB or window(V, z, r)); out = []
    for blk, oth, ow in ((A, B, wB), (B, A, wA)):
        for u in blk:
            partner = blk[0] if u == blk[1] else blk[1]
            for N in ((), (partner,), oth, (partner,) + oth):
                for j in slots_of(V, u):
                    if j in ow and (j + 1) % V in ow: out.append((u, j, tuple(sorted(N))))
    return out

def own_slots(V, y, r, other=()):
    """own-slot (u,j,N) triples of pair {y,y+1}, summed over the two partner states (other pairs out)"""
    A = (y, (y + 1) % V); w = set(window(V, y, r)); out = []
    for u in A:
        partner = A[0] if u == A[1] else A[1]
        for N in ((), (partner,)):
            for j in slots_of(V, u):
                if j in w and (j + 1) % V in w: out.append((u, j, N))
    return out

def pair_block_orderings(pairs):
    for perm in itertools.permutations(pairs):
        for flips in itertools.product((0, 1), repeat=len(pairs)):
            o = []
            for P, f in zip(perm, flips): o += list(P[::-1] if f else P)
            yield tuple(o)

def ordering_slots(V, order):
    return [(order[i], j, tuple(sorted(order[:i]))) for i in range(len(order)) for j in slots_of(V, order[i])]
