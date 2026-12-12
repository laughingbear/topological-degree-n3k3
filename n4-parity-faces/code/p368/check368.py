"""P368: library-free exact self-check of the hand proof of Conjecture C (the conflict lemma).  SELF-CHECKED, UNREVIEWED.

Pure standard library (fractions, json, random).  Every arithmetic step is exact (ints / Fractions).
Notation as in P361/P364/P367.  g = list of N vectors in R^3 (labels 0..N-1); pair (i, j), j >= i+2, crosses iff
S_ij = {i-1, i, j-1, j} is crossing (0 in int conv); iota(i, j) = -sign det(g_i, g_{j-1}, g_j).
Parity block B(s, t) = T(2s-1, 2t), labels t0..t5 = a-1, a, a+1, b-1, b, b+1 (a = 2s-1, b = 2t); facets around E = [N] - T are the
edges {u, v} with T - {u, v} crossing (reviewed fact: they form one cycle, consecutive facets share a ridge E + {v}).

Steps of the hand proof that are checked on every conflict pair (see the P368 record, section 2):
  S1  the face's edge graph is one 2-regular cycle (reviewed fact; checked, not assumed)
  S2  the shared 4-set's facet is the edge predicted by Lemma G (X: t0t1 lower / t1t2 upper; Y: t3t4 lower / t4t5 upper) and is on the cycle
  S3  the outer endpoint w of the shared edge (t0 / t2 / t3 / t5) carries exactly one H-edge of the tile; the missing tile pair is the other
      H-edge at w  (Corollary M: X lower misses in row 2s, X upper in row 2s+1, Y lower in column 2t+1, Y upper in column 2t+2)
  S4  cycle order: the shared edge S, then H1 (the H-edge at w), H2 (the corner pair), H3 are consecutive cycle edges, in this order
      (one of the two directions)
  S5  identities R2, C1, C2 hold on each crossing tile pair (they are checked on every crossing pair of the state too)
        R1 (definition) iota(i,j) = -sgn det(g_i, g_{j-1}, g_j)
        R2 (i,j) crosses => iota(i,j) =  sgn det(g_{i-1}, g_{j-1}, g_j)
        C1 (i,j) crosses => iota(i,j) = -sgn det(g_{i-1}, g_i, g_j)
        C2 (i,j) crosses => iota(i,j) =  sgn det(g_{i-1}, g_i, g_{j-1})
  S6  Lemma D: X: D = sgn det(g_{2t-1}, g_{2t}, g_{2t+1}); iota(2s, 2t) = iota(2s, 2t+1) = D (crossing or not), and iota(2s+1, j) = -D for
      a crossing pair (2s+1, j), j in {2t, 2t+1}.  Y: D = sgn det(g_{2s-2}, g_{2s-1}, g_{2s}); iota(i, 2t+1) = D and iota(i, 2t+2) = -D for
      crossing pairs, i in {2s-1, 2s}.  Hence iota(H1) = +D on the lower face and -D on the upper face.
  S7  alternation: iota(H1) = -iota(H2) = iota(H3)
  S8  P367's certificate, computed independently from the cycle order: (i) H-coefficients = eps_f * iota; normalised shared
      coefficient eps_f * c_f = -iota(H1) (predicted); (ii) opposite in the two faces; and the linear-form identity
      eps_1 * rel_1 + eps_2 * rel_2 = sum over the six H-facets of iota * eta  (so the six contribute <= 2 + 2 = 4).

usage:
  python3 check368.py states FILE.json [...]        every conflict pair in stored states ('tight', 'states' or a plain list; field 'g')
  python3 check368.py random NSAMP SEED [R]          random integer configurations meeting the hypotheses (X and Y, k = 4..8)
  python3 check368.py negctl NSAMP SEED [R]          negative controls: each mutated claim must FAIL on some instance
"""
import sys, json, random, collections
from fractions import Fraction as Fr


class NonGeneric(Exception):
    pass


def sgn(x):
    return (x > 0) - (x < 0)


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def crossing(g, Q):
    """0 in int conv g_Q for a 4-set Q: the (unique up to scale) dependence sum lam_r g_r = 0 is one-signed (Cramer)."""
    a, b, c, d = (g[x] for x in sorted(Q))
    s = (sgn(det3(b, c, d)), -sgn(det3(a, c, d)), sgn(det3(a, b, d)), -sgn(det3(a, b, c)))
    if 0 in s:
        raise NonGeneric(Q)
    return s[0] == s[1] == s[2] == s[3]


def iota(g, i, j):
    return -sgn(det3(g[i], g[j - 1], g[j]))


def Sset(i, j):
    return (i - 1, i, j - 1, j)


def crosses(g, p):
    return crossing(g, Sset(*p))


def face_cycle(g, T):
    """edges {u, v} of T with T - {u, v} crossing, in cyclic order; raises if not one 2-regular cycle (S1)."""
    edges = [frozenset((u, v)) for x, u in enumerate(T) for v in T[x + 1:]
             if crossing(g, [y for y in T if y not in (u, v)])]
    if not edges:
        return []
    adj = collections.defaultdict(list)
    for e in edges:
        for v in e:
            adj[v].append(e)
    if any(len(x) != 2 for x in adj.values()):
        raise ValueError('S1: edge graph not 2-regular')
    cyc = [edges[0]]
    v = next(iter(edges[0]))
    while True:
        nxt = adj[v][0] if adj[v][1] == cyc[-1] else adj[v][1]
        if nxt == cyc[0]:
            break
        cyc.append(nxt)
        (v,) = nxt - {v}
    if len(cyc) != len(edges):
        raise ValueError('S1: more than one cycle')
    return cyc


def tile(a, b):
    return [(a, b), (a, b + 1), (a + 1, b), (a + 1, b + 1)]


def H_edge(T, p):
    return frozenset(x for x in T if x not in Sset(*p))


def faces_of(kind, s, t):
    """(lower, upper) as (a, b, index of shared edge's endpoints in T, index of w), and the shared 4-set."""
    if kind == 'X':
        Q = (2 * s, 2 * t - 1, 2 * t, 2 * t + 1)
        return [(2 * s - 1, 2 * t, (0, 1), 0), (2 * s + 1, 2 * t, (1, 2), 2)], Q
    Q = (2 * s - 2, 2 * s - 1, 2 * s, 2 * t + 1)
    return [(2 * s - 1, 2 * t, (3, 4), 3), (2 * s - 1, 2 * t + 2, (4, 5), 5)], Q


def identities_ok(g, p, flip=None):
    """S5 on one crossing pair p = (i, j).  flip: name of an identity to assert with the WRONG sign (negative control)."""
    i, j = p
    io = iota(g, i, j)
    r2 = sgn(det3(g[i - 1], g[j - 1], g[j]))
    c1 = -sgn(det3(g[i - 1], g[i], g[j]))
    c2 = sgn(det3(g[i - 1], g[i], g[j - 1]))
    vals = {'R2': r2, 'C1': c1, 'C2': c2}
    if flip in vals:
        vals[flip] = -vals[flip]
    return all(v == io for v in vals.values())


def check_pair(g, kind, s, t, T_ = None, ctl=None, rng=None):
    """Check S1-S8 on one conflict pair (hypotheses assumed verified by the caller).  Returns (ok, failed-step label)."""
    faces, Q = faces_of(kind, s, t)
    if kind == 'X':
        D = sgn(det3(g[2 * t - 1], g[2 * t], g[2 * t + 1]))
    else:
        D = sgn(det3(g[2 * s - 2], g[2 * s - 1], g[2 * s]))
    norm = []
    form = collections.Counter()   # eps_1 rel_1 + eps_2 rel_2 as a linear form in eta (keys: facet = complement 4-set)
    Hiota = {}
    for side, (a, b, se, wi) in enumerate(faces):
        T = [a - 1, a, a + 1, b - 1, b, b + 1]
        if ctl == 'wrong_edge_position':           # put the shared edge one slot over (must break S2)
            se = (se[0] + 1, se[1] + 1) if se[1] < 5 else (se[0] - 1, se[1] - 1)
        try:
            cyc = face_cycle(g, T)
        except ValueError:
            return False, 'S1'
        Sedge = frozenset((T[se[0]], T[se[1]]))
        if Sedge != frozenset(x for x in T if x not in Q) or Sedge not in cyc:
            return False, 'S2'
        w = T[wi]
        tp = tile(a, b)
        cr = [p for p in tp if crosses(g, p)]
        miss = [p for p in tp if p not in cr]
        if len(cr) != 3:
            return False, 'hyp'
        Hm = {H_edge(T, p): p for p in cr}
        if not all(e in cyc for e in Hm):
            return False, 'S3'
        at_w = [e for e in Hm if w in e]
        Hall_w = [p for p in tp if w in H_edge(T, p)]
        if len(at_w) != 1 or w not in H_edge(T, miss[0]):
            return False, 'S3'
        # Corollary M: missing pair in the predicted row / column
        pred_row_col = {('X', 0): ('row', 2 * s), ('X', 1): ('row', 2 * s + 1),
                        ('Y', 0): ('col', 2 * t + 1), ('Y', 1): ('col', 2 * t + 2)}[(kind, side)]
        mp = miss[0]
        if (pred_row_col[0] == 'row' and mp[0] != pred_row_col[1]) or (pred_row_col[0] == 'col' and mp[1] != pred_row_col[1]):
            return False, 'S3-M'
        H1e = at_w[0]
        H1 = Hm[H1e]
        corner = [p for p in cr if all((p[0] == q[0]) or (p[1] == q[1]) for q in cr)]
        if len(corner) != 1:
            return False, 'S4'
        H2 = corner[0]
        H3 = [p for p in cr if p not in (H1, H2)][0]
        # S4: S, H1, H2, H3 consecutive on the cycle (one direction)
        m = len(cyc)
        iS = cyc.index(Sedge)
        seqf = [cyc[(iS + r) % m] for r in range(4)]
        seqb = [cyc[(iS - r) % m] for r in range(4)]
        want = [Sedge, H_edge(T, H1), H_edge(T, H2), H_edge(T, H3)]
        if seqf != want and seqb != want:
            return False, 'S4'
        # S5
        flip = ctl[5:] if ctl and ctl.startswith('flip_') else None
        if not all(identities_ok(g, p, flip) for p in cr):
            return False, 'S5'
        # S6 (Lemma D)
        pred = D if side == 0 else -D
        if ctl == 'lemmaD_wrong_sign':
            pred = -pred
        if ctl == 'lemmaD_wrong_row' and kind == 'X':
            # claim the D value for the OTHER row of the tile (row a on the lower face, row a+1 on the upper): must fail somewhere
            alt = [p for p in cr if p[0] != H1[0]]
            if any(iota(g, *p) != pred for p in alt):
                return False, 'S6'
        if iota(g, *H1) != pred:
            return False, 'S6'
        if kind == 'X' and side == 0:
            if not (iota(g, 2 * s, 2 * t) == D == iota(g, 2 * s, 2 * t + 1)):   # crossing or not
                return False, 'S6'
        # S7
        if not (iota(g, *H1) == -iota(g, *H2) == iota(g, *H3)):
            return False, 'S7'
        # S8: P367's certificate computed independently from the cycle order (no use of H1/H2/H3 labels)
        cyc_used = list(cyc)
        if ctl == 'shuffle_cycle':
            rng.shuffle(cyc_used)
        four = [e for e in cyc_used if e in Hm or e == Sedge]
        if len(four) != 4:
            return False, 'S8'
        coef = {e: (-1) ** r for r, e in enumerate(four)}
        ratios = {coef[e] * iota(g, *Hm[e]) for e in Hm}
        if len(ratios) != 1:
            return False, 'S8(i)'
        eps = ratios.pop()
        nshared = eps * coef[Sedge]
        if ctl != 'shuffle_cycle' and nshared != -iota(g, *H1):
            return False, 'S8-pred'
        norm.append(nshared)
        Qkey = tuple(sorted(Q))
        for e, c in coef.items():
            key = Qkey if e == Sedge else tuple(sorted(Sset(*Hm[e])))
            form[key] += eps * c
        for e, p in Hm.items():
            Hiota[tuple(sorted(Sset(*p)))] = iota(g, *p)
    if ctl == 'same_sign_shared':
        norm[1] = -norm[1]
    if norm[0] != -norm[1]:
        return False, 'S8(ii)'
    form = {k: v for k, v in form.items() if v != 0}
    if form != Hiota or len(Hiota) != 6:
        return False, 'S8-identity'
    return True, 'ok'


def conflict_pairs(g):
    """all (kind, s, t) conflict pairs of a stored state, plus the count of adjacent 3-3 pairs with a non-crossing shared 4-set."""
    N = len(g); k = (N - 2) // 2
    c3 = set()
    for s in range(1, k + 1):
        for t in range(s + 2, k + 1):
            if sum(crosses(g, p) for p in tile(2 * s - 1, 2 * t)) == 3:
                c3.add((s, t))
    out, noncross = [], 0
    for (s, t) in sorted(c3):
        for kind, nb in (('X', (s + 1, t)), ('Y', (s, t + 1))):
            if nb not in c3:
                continue
            _, Q = faces_of(kind, s, t)
            if crossing(g, Q):
                out.append((kind, s, t))
            else:
                noncross += 1
    return out, noncross


def global_identities(g):
    N = len(g); bad = 0; n = 0
    for i in range(1, N):
        for j in range(i + 2, N):
            if crosses(g, (i, j)):
                n += 1
                bad += not identities_ok(g, (i, j))
    return n, bad


def load_states(fn):
    D = json.load(open(fn))
    if isinstance(D, dict):
        D = D.get('states') or D.get('tight') or []
    return D


def mode_states(files):
    tally = collections.Counter()
    seen = set()
    for fn in files:
        for st in load_states(fn):
            key = json.dumps(st['g'])
            if key in seen:
                tally['duplicate states skipped'] += 1
                continue
            seen.add(key)
            g = [tuple(Fr(x) for x in v) for v in st['g']]
            V = len(g) + 1
            tally['states'] += 1
            n, bad = global_identities(g)
            tally['crossing pairs (R2/C1/C2 checked)'] += n
            tally['identity failures'] += bad
            cps, nc = conflict_pairs(g)
            tally['adjacent 3-3 pairs, shared not crossing'] += nc
            for (kind, s, t) in cps:
                ok, why = check_pair(g, kind, s, t)
                tally['V=%d %s conflict pairs' % (V, kind)] += 1
                tally['result %s' % why] += 1
    return tally


def random_instance(rng, R, construct=None):
    """random integer configuration with one conflict pair (kind, s, t) meeting the hypotheses; only the 8 used labels matter."""
    kind = rng.choice('XY')
    if construct is None:
        construct = rng.random() < 0.5
    k = rng.randint(4, 8)
    if kind == 'X':
        s = rng.randint(1, k - 3); t = rng.randint(s + 3, k)
        labels = sorted(set(range(2 * s - 2, 2 * s + 3)) | {2 * t - 1, 2 * t, 2 * t + 1})
    else:
        s = rng.randint(1, k - 3); t = rng.randint(s + 2, k - 1)
        labels = sorted({2 * s - 2, 2 * s - 1, 2 * s} | set(range(2 * t - 1, 2 * t + 4)))
    N = 2 * k + 2
    tries = 0
    while True:
        tries += 1
        g = [None] * N
        for l in labels:
            g[l] = tuple(rng.randint(-R, R) for _ in range(3))
        faces, Q = faces_of(kind, s, t)
        if construct:
            # make the shared 4-set crossing by construction: last label of Q = -(positive integer combination of the other three)
            lam = [rng.randint(1, 4) for _ in range(3)]
            q = [g[x] for x in Q]
            g[Q[3]] = tuple(-sum(lam[r] * q[r][c] for r in range(3)) for c in range(3))
        try:
            if not crossing(g, Q):
                continue
            if not all(sum(crosses(g, p) for p in tile(a, b)) == 3 for (a, b, _, _) in faces):
                continue
            if any(det3(g[x], g[y], g[z]) == 0 for xi, x in enumerate(labels) for yi, y in enumerate(labels[xi + 1:], xi + 1)
                   for z in labels[yi + 1:]):
                continue
            return g, kind, s, t, tries
        except NonGeneric:
            continue


def mode_random(nsamp, seed, R):
    rng = random.Random(seed)
    tally = collections.Counter()
    for _ in range(nsamp):
        g, kind, s, t, tries = random_instance(rng, R)
        tally['tries'] += tries
        ok, why = check_pair(g, kind, s, t)
        tally['%s %s' % (kind, why)] += 1
        # corollary bookkeeping: which pair is missing on each face (by name relative to the tile)
        for side, (a, b, _, _) in enumerate(faces_of(kind, s, t)[0]):
            mp = [p for p in tile(a, b) if not crosses(g, p)][0]
            tally['%s face%d missing (a%+d, b%+d)' % (kind, side, mp[0] - a, mp[1] - b)] += 1
    return tally


CONTROLS = ['flip_R2', 'flip_C1', 'flip_C2', 'lemmaD_wrong_sign', 'lemmaD_wrong_row', 'shuffle_cycle',
            'wrong_edge_position', 'same_sign_shared']


def mode_negctl(nsamp, seed, R):
    rng = random.Random(seed)
    inst = [random_instance(rng, R) for _ in range(nsamp)]
    tally = collections.Counter()
    for ctl in CONTROLS:
        for (g, kind, s, t, _) in inst:
            ok, why = check_pair(g, kind, s, t, ctl=ctl, rng=rng)
            tally['%s: %s' % (ctl, 'passes' if ok else 'FAILS at ' + why)] += 1
    # hypothesis controls on random generic configurations: the lemmas' crossing hypotheses are needed
    #   row:    iota(i+1, j) = -iota(i, j) when only (i, j) crosses (not (i+1, j))            -> must fail sometimes
    #   column: iota(i, j+1) = -iota(i, j) when exactly one of (i, j), (i, j+1) crosses       -> must fail sometimes
    #   Lemma D (X upper) without the pair crossing: iota(2s+1, j) = -D for a NON-crossing (2s+1, j) -> must fail sometimes
    for _ in range(nsamp):
        g = [tuple(rng.randint(-R, R) for _ in range(3)) for _ in range(8)]
        try:
            i, j = 1, 5
            if crosses(g, (i, j)) and not crosses(g, (i + 1, j)):
                tally['row lemma without (i+1,j) crossing: %s' % ('holds' if iota(g, i + 1, j) == -iota(g, i, j) else 'FAILS')] += 1
            i, j = 1, 4
            if crosses(g, (i, j)) != crosses(g, (i, j + 1)):
                tally['column lemma with one of the two crossing: %s' % ('holds' if iota(g, i, j + 1) == -iota(g, i, j) else 'FAILS')] += 1
            # X with s = 1, t = 3 on labels 2, 5, 6, 7 (shared) and pair (3, 6)
            if crossing(g, (2, 5, 6, 7)) and not crosses(g, (3, 6)):
                D = sgn(det3(g[5], g[6], g[7]))
                tally['Lemma D upper without pair crossing: %s' % ('holds' if iota(g, 3, 6) == -D else 'FAILS')] += 1
        except NonGeneric:
            pass
    return tally


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'states':
        res = mode_states(sys.argv[2:])
    elif mode == 'random':
        res = mode_random(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 6)
    elif mode == 'negctl':
        res = mode_negctl(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 6)
    else:
        sys.exit(__doc__)
    for kk in sorted(res):
        print('%s: %s' % (kk, res[kk]))
