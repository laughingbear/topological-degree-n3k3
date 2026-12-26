# Cyclic-7 model, written from the definitions (reader 2).
# A structure on a set E of corners = a 3|3 split of every 6-subset such that every 7-subset is "cyclic":
# there is a cyclic order of the 7 in which, for every i, the six others alternate.
# A split of a 6-set T is stored as frozenset(part containing min(T)).
import itertools

def alt_split(order6):
    """order6: list of 6 labels in cyclic order -> split part containing min label."""
    A = frozenset(order6[0::2]); B = frozenset(order6[1::2])
    return A if min(order6) in A else B

def hept_splits(order7):
    """all 7 splits of a heptagon given by cyclic order."""
    out = {}
    for i in range(7):
        o6 = order7[:i] + order7[i+1:]
        out[frozenset(o6)] = alt_split(o6)
    return out

def all_cyclic_orders(labels):
    """cyclic orders of the labels up to rotation and reflection."""
    labels = list(labels)
    f = labels[0]; rest = labels[1:]
    seen = []
    for p in itertools.permutations(rest):
        if p[0] < p[-1]:
            seen.append([f] + list(p))
    return seen

def partner(split_part, T, s):
    """split given as part containing min(T); return P_s(T-s): s's part minus s."""
    part = split_part if s in split_part else frozenset(T) - split_part
    return part - {s}

def extensions(order7, u='U'):
    """All ways to add one corner u to the heptagon order7 (cyclic model).
    Returns list of dicts K(frozenset, 5 corners of J) -> P_u(K) (frozenset of 2)."""
    J = list(order7)
    HS = hept_splits(J)
    slots = []
    for j in J:
        T = [e for e in J if e != j]
        ST = HS[frozenset(T)]
        cands = set()
        for o in all_cyclic_orders([u] + T):
            o6 = [e for e in o if e != u]
            if alt_split(o6) != ST:
                continue
            # partner pairs of u for K = T - j'
            tup = []
            for jp in T:
                oo = [e for e in o if e != jp]
                S = alt_split(oo)
                tup.append((frozenset(T) - {jp}, partner(S, oo, u)))
            cands.add(frozenset(tup))
        slots.append([dict(c) for c in cands])
    res = []
    def bt(i, cur):
        if i == len(slots):
            res.append(dict(cur)); return
        for c in slots[i]:
            ok = True
            for K, P in c.items():
                if K in cur and cur[K] != P:
                    ok = False; break
            if ok:
                new = dict(cur); new.update(c)
                bt(i + 1, new)
    bt(0, {})
    return res

class Struct:
    """structure on corners: splits dict frozenset(6) -> part containing min."""
    def __init__(self, splits):
        self.sp = splits
    def split(self, T):
        T = frozenset(T)
        A = self.sp[T]
        return A, T - A
    def P(self, s, K):
        T = frozenset(K) | {s}
        A, B = self.split(T)
        return (A if s in A else B) - {s}
    def same(self, T, a, b):
        A, B = self.split(T)
        return (a in A) == (b in A)
    def shadow(self, e1, e2, L, E):
        """e1e2|L within corner set E (shadow picture as definition)."""
        L = frozenset(L)
        for p in E:
            if p in L or p == e1 or p == e2:
                continue
            A, B = self.split(L | {p, e1, e2})
            Lpart = A if min(L) in A else B
            if Lpart != L:
                return False
        return True
    def deg3_links(self, e1, e2, E):
        others = [p for p in E if p not in (e1, e2)]
        return [frozenset(L) for L in itertools.combinations(others, 3) if self.shadow(e1, e2, L, E)]

def build_struct(order7, ext, u):
    sp = dict(hept_splits(list(order7)))
    for K, P in ext.items():
        T = K | {u}
        part = P | {u}
        sp[T] = part if min(T) in part else T - part
    return Struct(sp)
