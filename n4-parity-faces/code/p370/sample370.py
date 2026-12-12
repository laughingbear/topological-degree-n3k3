"""P370: random 8-vector configurations for the block-window lemma (library: referee reflib8, exact integers; no scipy).
N = 8 (k = 3): block B(1,3) = T(1,6) = {0,1,2,5,6,7}; X case: window W(2) = T(3,6) = {2..7}, shared X = {2,5,6,7};
Y case: window W(1) = T(1,4) = {0..5}, shared Y = {0,1,2,5}.  Hypotheses: block tile has exactly 3 crossing pairs, shared 4-set crossing.
For each sample: window crossing set (names Sl, a3, a4, b3, b4, Su as in P370), window cycle, and whether the certificate exists:
3 window H-facets A, B, C with S, A, B, C in cyclic order, iota(A) = -iota(B) = iota(C), and window normalised shared coefficient
-iota(A) opposite to the block's normalised shared coefficient (computed from the block cycle as in P367/P368).
usage: python3 sample370.py SAMPLES RANGE SEED OUT.log"""
import sys, os, random, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R

def tile_pairs(s, t):
    return [(2*s-1, 2*t), (2*s-1, 2*t+1), (2*s, 2*t), (2*s, 2*t+1)]

def cyc_masks(g, T):
    return [R.Qmask_of_edge(T, e) for e in R.cycle_from_path(g, T)]

def block_norm(g, cp, Qm):
    T = R.T_of(1, 6); cyc = cyc_masks(g, T)
    Hm = {R.S(*p): R.iota(g, *p) for p in tile_pairs(1, 3) if p in cp}
    four = [m for m in cyc if m in Hm or m == Qm]
    if len(four) != 4:
        return None
    coef = {m: (-1) ** i for i, m in enumerate(four)}
    rat = {coef[m] * Hm[m] for m in Hm}
    if len(rat) != 1:
        return None
    eps = rat.pop()
    return eps * coef[Qm]

def window_cert(g, cp, a, Qm, want):
    T = R.T_of(a, a + 3); cyc = cyc_masks(g, T)
    names = {(a, a+2): 'Sl', (a, a+3): 'a3', (a, a+4): 'a4', (a+1, a+3): 'b3', (a+1, a+4): 'b4', (a+2, a+4): 'Su'}
    H = {R.S(*p): (nm, R.iota(g, *p)) for p, nm in names.items() if p in cp}
    n = len(cyc); iS = cyc.index(Qm)
    found = []
    for d in (1, -1):
        order = [cyc[(iS + d * q) % n] for q in range(1, n)]
        hs = [m for m in order if m in H]
        for A, B, C in itertools.combinations(hs, 3):   # combinations keep the cyclic order
            iA, iB, iC = H[A][1], H[B][1], H[C][1]
            if iA == -iB == iC and -iA == -want:
                found.append(H[A][0] + H[B][0] + H[C][0])
    cr = ' '.join(sorted(nm for p, nm in names.items() if p in cp))
    pos = {x: i for i, x in enumerate(T)}
    cycs = []
    for e in R.cycle_from_path(g, T):
        m = R.Qmask_of_edge(T, e)
        cycs.append('t%dt%d:%s' % (pos[e[0]], pos[e[1]], 'S' if m == Qm else (H[m][0] if m in H else 'n')))
    i = [c.endswith(':S') for c in cycs].index(True)
    cycs = cycs[i:] + cycs[:i]
    return cr, ' '.join(cycs), found

nS, Rg, seed, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
rng = random.Random(seed)
tab = collections.Counter(); tried = 0
while sum(v for k, v in tab.items() if k[0] == 'hyp') < nS and tried < 50 * nS:
    tried += 1
    g = [tuple(rng.randint(-Rg, Rg) for _ in range(3)) for _ in range(8)]
    if not R.generic(g):
        continue
    cp = R.crossing_pairs(g)
    if sum(p in cp for p in tile_pairs(1, 3)) != 3:
        continue
    for kind, a, Q in (('X', 3, (2, 5, 6, 7)), ('Y', 1, (0, 1, 2, 5))):
        if not R.crossing(g, Q):
            continue
        Qm = R.mask(Q)
        want = block_norm(g, cp, Qm)
        if want is None:
            tab[('blockfail', kind)] += 1; continue
        cr, cy, found = window_cert(g, cp, a, Qm, want)
        wt = sum(nm in cr.split() for nm in ('a3', 'a4', 'b3', 'b4'))
        tab[('hyp', kind)] += 1
        tab[(kind, 'wtile=%d' % wt, 'cert' if found else 'NOCERT', cr, cy)] += 1
with open(out, 'w') as fh:
    fh.write('samples tried %d; %s\n' % (tried, {k: v for k, v in tab.items() if k[0] in ('hyp', 'blockfail')}))
    for kk in sorted((k for k in tab if k[0] in ('X', 'Y')), key=lambda k: (k[0], k[1], k[2], -tab[k])):
        fh.write('%s %s %s cross={%s} cycle: %s  [%d]\n' % (kk[0], kk[1], kk[2], kk[3], kk[4], tab[kk]))
print(open(out).read()[:8000])
