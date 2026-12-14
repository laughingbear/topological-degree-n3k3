"""Item 1(c) (OWN, exhaustive combinatorics): for each 6-set shape that can hold >= 4 domino 4-sets, and each subset C (|C| >= 4)
of its domino 4-sets declared 'crossing', enumerate EVERY candidate cell: a simple cycle u_1 .. u_m (3 <= m <= 6) on the six labels,
whose edges e_t = {u_t, u_t+1} are the complements T \\ S_t of the positive 4-sets S_t.  A candidate is admissible iff the domino
4-sets among its S_t are exactly C (a positive domino 4-set IS a crossing pair; a non-crossing domino 4-set is not positive).
Report, per (shape, C), the number of admissible cycles and the set of induced cyclic orders of C (up to rotation and reflection).
If that set has one element, the cyclic order of the crossing pairs in the cell is forced by the crossing set alone.
Also reports the domino 4-sets per shape, to confirm the three shapes of CLAIMS 1f."""
import itertools, sys
out = open(sys.argv[1], 'w') if len(sys.argv) > 1 else sys.stdout
def P(*a): s = ' '.join(map(str, a)); print(s); out.write(s + '\n')

def shapes6():
    """all run-length shapes of 6 labels with gaps: represent by concrete label sets with gaps >= 2 between runs"""
    res = {}
    for comp in [(6,), (5, 1), (1, 5), (4, 2), (2, 4), (3, 3), (4, 1, 1), (1, 4, 1), (1, 1, 4), (3, 2, 1), (3, 1, 2), (2, 3, 1),
                 (2, 1, 3), (1, 3, 2), (1, 2, 3), (2, 2, 2), (3, 1, 1, 1), (2, 2, 1, 1), (2, 1, 2, 1), (2, 1, 1, 2), (1, 2, 2, 1),
                 (1, 2, 1, 2), (1, 1, 2, 2), (2, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1)]:
        T = []; x = 0
        for r in comp:
            T += list(range(x, x + r)); x += r + 1
        res[comp] = tuple(T)
    return res

def dominoes(T):
    """domino 4-sets {i-1,i,j-1,j} (i+2 <= j) inside T"""
    D = []
    for i in range(1, max(T) + 1):
        for j in range(i + 2, max(T) + 1):
            S = (i - 1, i, j - 1, j)
            if all(x in T for x in S): D.append(S)
    return D

def cycles_on(labels):
    """all simple cycles (as tuples of labels, canonical: start at min, smaller neighbour second) of length 3..len(labels)"""
    res = set()
    for m in range(3, len(labels) + 1):
        for sub in itertools.combinations(labels, m):
            a = sub[0]
            for perm in itertools.permutations(sub[1:]):
                if perm[0] > perm[-1]: continue
                res.add((a,) + perm)
    return sorted(res)

def canon(seq):
    c = []
    for r in range(len(seq)):
        rot = seq[r:] + seq[:r]; c.append(tuple(rot)); c.append(tuple(rot[::-1]))
    return min(c)

for comp, T in shapes6().items():
    D = dominoes(T)
    if len(D) < 4:
        P('shape %-16s T %s: %d domino 4-sets (cannot hold 4 crossing pairs)' % (comp, T, len(D))); continue
    P('shape %-16s T %s: domino 4-sets %s' % (comp, T, D))
    Dset = set(D); cyc = cycles_on(T)
    for r in range(4, len(D) + 1):
        for C in itertools.combinations(D, r):
            Cs = set(C); orders = set(); nadm = 0
            for u in cyc:
                m = len(u); Ss = []
                for t in range(m):
                    e = {u[t], u[(t + 1) % m]}; Ss.append(tuple(sorted(set(T) - e)))
                doms = [S for S in Ss if S in Dset]
                if set(doms) != Cs: continue
                nadm += 1; orders.add(canon([S for S in Ss if S in Cs]))
            if nadm:
                P('   C = %s: %d admissible cycles, %d cyclic order(s) of C: %s' % (C, nadm, len(orders), sorted(orders)))
            else:
                P('   C = %s: no admissible cycle (impossible crossing set)' % (C,))
