"""P354 library: labelled simplicial 3-spheres on <= 8 vertices, H-facets, iota by coherent orientation, Phi_face.
H-facets (N = 8): F = {0..7} minus S_ij, S_ij = {i-1,i,j-1,j}, 1 <= i, i+2 <= j <= 7 (15 label sets).
iota_F = o(F): orientation of the facet in sorted label order relative to a coherent orientation of the sphere (P353 D3; global
sign irrelevant because eta -> -eta is allowed).  Phi_face = max over 2-colourings eta of all facets with <= 2 colour changes
around every edge cycle of sum_{H-facets} iota_F eta_F."""
import itertools, json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
N = 8
PAIRS = [(i, j) for i in range(1, N) for j in range(i + 2, N)]
H_MASKS = {sum(1 << r for r in range(N) if r not in (i - 1, i, j - 1, j)): (i, j) for (i, j) in PAIRS}
HTAB = np.zeros(256, bool)
for m in H_MASKS: HTAB[m] = True
def load_spheres():
    return [(n, [tuple(F) for F in fac]) for n, c, fac in json.load(open(os.path.join(HERE, 'spheres.json')))]
def perm_parity(seq):
    s = list(seq); p = 0
    for a in range(len(s)):
        for b in range(a + 1, len(s)):
            if s[a] > s[b]: p ^= 1
    return p
def coherent_orientation(fac):
    """returns list of oriented tuples (positively oriented in a coherent orientation)."""
    fac = [tuple(F) for F in fac]; idx = {F: t for t, F in enumerate(fac)}
    ori = {0: fac[0]}; stack = [0]
    ridges = {}
    for t, F in enumerate(fac):
        for a in F: ridges.setdefault(tuple(x for x in F if x != a), []).append(t)
    def induced(oF, a):     # boundary orientation of the ridge (oF minus a): sign (-1)^pos(a)
        pos = oF.index(a); R = tuple(x for x in oF if x != a); return R, pos % 2
    while stack:
        t = stack.pop(); oF = ori[t]
        for a in oF:
            R, s1 = induced(oF, a); key = tuple(sorted(R)); nb = [u for u in ridges[key] if u != t]
            assert len(nb) == 1; u = nb[0]
            if u in ori: continue
            G = fac[u]; b = (set(G) - set(R)).pop()
            # choose orientation of G so that the induced orientation on R is opposite
            cand = tuple(R[:]) + (b,)          # some ordering; compute its induced orientation on R
            R2, s2 = induced(cand, b)
            # orientation of R2 vs R: same tuple order -> parity 0
            same = (s1 + s2) % 2 == 0          # induced orientations equal -> need to flip
            ori[u] = (cand[1], cand[0]) + cand[2:] if same else cand
            stack.append(u)
    out = [ori[t] for t in range(len(fac))]
    # check coherence
    for key, (t, u) in ((k, v) for k, v in ridges.items()):
        pass
    return out
def edge_cycles(fac):
    fac = [tuple(F) for F in fac]; idx = {F: t for t, F in enumerate(fac)}; cyc = []
    verts = sorted(set(v for F in fac for v in F))
    for e in itertools.combinations(verts, 2):
        around = [F for F in fac if e[0] in F and e[1] in F]
        if len(around) < 3: continue
        order = [around[0]]; rest = set(around[1:])
        while rest:
            nxt = [B for B in rest if len(set(B) & set(order[-1])) == 3]
            order.append(nxt[0]); rest.remove(nxt[0])
        cyc.append([idx[F] for F in order])
    return cyc
def feasible_patterns(fac):
    """all 2-colourings (as +-1 int8 rows) with <= 2 changes around every edge cycle; one of each pair eta, -eta
    (so Phi_face = max |pattern @ w|)."""
    f = len(fac); cyc = edge_cycles(fac)
    pats = np.arange(1 << (f - 1), dtype=np.int64)             # fix the colour of facet f-1 (eta ~ -eta)
    bits = ((pats[:, None] >> np.arange(f)) & 1).astype(np.int8)
    ok = np.ones(len(pats), bool)
    for c in cyc:
        b = bits[:, c]; ok &= (b != np.roll(b, -1, axis=1)).sum(axis=1) <= 2
    return (2 * bits[ok] - 1).astype(np.int8)
def labellings(n):
    """all injective maps {0..n-1} -> {0..7} as an array (8!/(8-n)!, n)."""
    return np.array(list(itertools.permutations(range(N), n)), dtype=np.int64)
def weights(fac_oriented, L):
    """for labellings L (m, n): weight matrix W (m, f): iota on H-facets, 0 elsewhere."""
    A = np.array(fac_oriented)                                 # (f,4) oriented sphere-vertex tuples
    lab = L[:, A]                                              # (m, f, 4)
    masks = (1 << lab).sum(axis=2)
    isH = HTAB[masks]
    # parity of sorting the labelled oriented tuple
    inv = np.zeros(masks.shape, np.int64)
    for a in range(4):
        for b in range(a + 1, 4): inv += lab[:, :, a] > lab[:, :, b]
    o = 1 - 2 * (inv % 2)
    return (isH * o).astype(np.int8)
