"""Item 4(b),(c): own computation of Phi_face for EVERY injective labelling by {0..7} of every simplicial 3-sphere with <= 8 vertices
(own sphere list out/spheres_own.json), own coherent orientation, own feasible-pattern enumeration; extremal types vs Theorem C."""
import sys, json, itertools, collections, time, math, numpy as np
sys.path.insert(0, '/home/claude/ref5'); from ref5lib import *
N = 8
PAIRS = pairs(N)
H_SETS = {F_of(i, j, N): (i, j) for (i, j) in PAIRS}
HTAB = np.zeros(256, bool)
for F in H_SETS: HTAB[sum(1 << r for r in F)] = True

def coherent_signs(fac):
    """o[F] = +-1 such that the orientations o[F]*[F sorted] are coherent (induced ridge orientations opposite).  BFS from facet 0.
    Rule: F = R+{u}, F' = R+{u'} sharing ridge R:  o(F') = -o(F) (-1)^{#(R<u) + #(R<u')}."""
    fac = [tuple(F) for F in fac]; idx = {F: t for t, F in enumerate(fac)}
    ridges = collections.defaultdict(list)
    for F in fac:
        for a in F: ridges[tuple(x for x in F if x != a)].append(F)
    o = {fac[0]: 1}; stack = [fac[0]]
    while stack:
        F = stack.pop()
        for u in F:
            R = tuple(x for x in F if x != u); nb = [G for G in ridges[R] if G != F]; assert len(nb) == 1
            G = nb[0]; u2 = [x for x in G if x not in R][0]
            val = -o[F] * (-1) ** (sum(1 for r in R if r < u) + sum(1 for r in R if r < u2))
            if G in o: assert o[G] == val, 'incoherent'
            else: o[G] = val; stack.append(G)
    assert len(o) == len(fac)
    # full coherence check over all ridges
    for R, (F, G) in ridges.items():
        u = [x for x in F if x not in R][0]; u2 = [x for x in G if x not in R][0]
        assert o[F] * (-1) ** sum(1 for r in R if r < u) == -o[G] * (-1) ** sum(1 for r in R if r < u2)
    return np.array([o[F] for F in fac])

def edge_cycles(fac):
    verts = sorted(set(v for F in fac for v in F)); idx = {F: t for t, F in enumerate(fac)}; cyc = []
    for e in itertools.combinations(verts, 2):
        around = [F for F in fac if e[0] in F and e[1] in F]
        if not around: continue
        assert len(around) >= 3
        order = [around[0]]; rest = set(around[1:])
        while rest:
            nxt = [B for B in rest if len(set(B) & set(order[-1])) == 3]; assert nxt
            order.append(nxt[0]); rest.remove(nxt[0])
        assert len(set(order[0]) & set(order[-1])) == 3
        cyc.append([idx[F] for F in order])
    return cyc

def feasible(fac):
    f = len(fac); cyc = edge_cycles(fac)
    pats = np.arange(1 << (f - 1), dtype=np.int64)
    bits = ((pats[:, None] >> np.arange(f)) & 1).astype(np.int8)
    ok = np.ones(len(pats), bool)
    for c in cyc:
        b = bits[:, c]; ok &= (b != np.roll(b, -1, axis=1)).sum(axis=1) <= 2
    return (2 * bits[ok] - 1).astype(np.int8), len(cyc)

def weights(fac, o, L):
    """L (m, n) labellings; returns W (m, f) = iota on H-facets (0 elsewhere) and U (m,)."""
    A = np.array(fac)                                   # (f,4) sorted vertex tuples
    lab = L[:, A]                                       # (m, f, 4) labels in vertex order
    masks = (1 << lab).sum(axis=2); isH = HTAB[masks]
    inv = np.zeros(masks.shape, np.int64)
    for a in range(4):
        for b in range(a + 1, 4): inv += lab[:, :, a] > lab[:, :, b]
    W = (isH * o[None, :] * (1 - 2 * (inv % 2))).astype(np.int8)
    return W, isH.sum(axis=1)

if __name__ == '__main__':
    spheres = json.load(open('/home/claude/ref5/out/spheres_own.json'))
    t0 = time.time(); total = 0; grand = collections.Counter(); per = []; extremal = []
    for s, rec in enumerate(spheres):
        n = rec['n']; fac = [tuple(F) for F in rec['facets']]; o = coherent_signs(fac)
        P, ne = feasible(fac); L = np.array(list(itertools.permutations(range(N), n)), dtype=np.int64)
        W, U = weights(fac, o, L); vals = np.empty(len(L), np.int64); Pf = P.astype(np.float32)
        for c in range(0, len(L), 2048):
            vals[c:c + 2048] = np.abs(Pf @ W[c:c + 2048].T.astype(np.float32)).max(axis=0).round().astype(np.int64)
        hist = collections.Counter(zip(U.tolist(), vals.tolist())); grand.update(hist); total += len(L)
        # also: pattern-free sanity: Phi_face <= U always
        assert (vals <= U).all()
        top = L[vals == 9]
        labelled_sets = {frozenset(tuple(sorted(int(l[v]) for v in F)) for F in fac) for l in top}
        per.append(dict(sphere=s, n=n, f=len(fac), edges=ne, feasible=len(P), labellings=len(L), maxU=int(U.max()), max_phi=int(vals.max()),
                        n_phi9=len(top), U_at_phi9=sorted(set(U[vals == 9].tolist())), n_labelled_sets_phi9=len(labelled_sets)))
        if len(top): extremal.append((s, [sorted(map(sorted, S)) for S in labelled_sets]))
        print(f'sphere {s:2d} n={n} f={len(fac):2d} edges={ne:2d} feasible patterns={len(P):6d} labellings={len(L):6d} maxU={U.max():2d} max Phi_face={vals.max()} '
              f'#(=9)={len(top)} U at 9={sorted(set(U[vals == 9].tolist()))} {time.time() - t0:.0f}s', flush=True)
    print(f'\nTOTAL labellings {total}; max Phi_face {max(p for (u, p) in grand)}; spheres with Phi_face = 9: {[s for s, lab in extremal]}')
    print('(U, Phi_face) histogram over all labellings:')
    for k in sorted(grand): print('   ', k, grand[k])
    print('labellings with U >= 10:', sum(c for (u, p), c in grand.items() if u >= 10), '; max Phi_face among them:', max(p for (u, p) in grand if u >= 10))
    print('max U:', max(u for (u, p) in grand))
    json.dump(dict(per=per, hist={f'{u},{p}': c for (u, p), c in grand.items()}, extremal=extremal), open('/home/claude/ref5/out/f9_own.json', 'w'))

    # (c) Theorem C's Gale polytopes (all 9 vertices) vs the extremal labelled facet sets; and is the extremal sphere C(8,4)?
    ext_sets = {frozenset(tuple(F) for F in S) for s, lab in extremal for S in lab}
    C = thmC(9); hits = []
    for v in range(9):
        g, h = planar_data(C, v); r = analyse(g); thm = frozenset(r['fac'].keys())
        hits.append((v, len(r['cross']), len(thm), thm in ext_sets))
    print('Theorem C V=9: per vertex (v, U, #facets, Gale labelled facet set is extremal):', hits)
    def gale_evenness(n):
        out = []
        for F in itertools.combinations(range(n), 4):
            if all(sum(1 for x in F if a < x < b) % 2 == 0 for a in range(n) for b in range(a + 1, n) if a not in F and b not in F): out.append(F)
        return frozenset(out)
    cyc = gale_evenness(8); print('standard C(8,4) (Gale evenness) has', len(cyc), 'facets; is an extremal labelled set:', cyc in ext_sets)
    for s, lab in extremal:
        rec = spheres[s]; fac = [tuple(F) for F in rec['facets']]
        # isomorphic to C(8,4)?  compare canonical forms
        from spheres_own import canon
        print(f'extremal sphere {s}: n={rec["n"]}, f={len(fac)}, |Aut|={rec["aut"]}, isomorphic to C(8,4): {canon(fac, 8) == canon(sorted(cyc), 8)}; labelled sets:')
        for S in lab: print('    ', S)
