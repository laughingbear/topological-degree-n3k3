# Exact tests of Lemmas 1-6, R2, E8 on data/ (reader 2). usage: python3 realtests.py nb|rec [start end]
import sys, itertools, random, glob, re, time
from geo import *
random.seed(12345)
C = {k: 0 for k in ['shapes','not33','L1_sets','L1_fail','L2_edges','L2_fail','E3_hdr_fail','C3','C3_fail','L4','L4_fail',
                     'L5','L5_fail','L6','L6_fail','R2pairs','R2_fail','E8_sets','E8_hyp','E8_fail','E8_both1_out']}

def dist(order, p, q):
    i, j = order.index(p), order.index(q); d = (j - i) % 7; return min(d, 7 - d)

def test_shape(S, hdrE3=None, full7=True, n7=300, n8=60):
    V = S.V; E = list(range(V)); C['shapes'] += 1
    for T, A in S.sp.items():
        if len(A) != 3: C['not33'] += 1
    # degree-3 edges of the whole shape (shadow picture)
    D3 = {}
    for e1, e2 in itertools.combinations(E, 2):
        L = S.deg3_links(e1, e2, E)
        assert len(L) <= 1
        if L: D3[frozenset((e1, e2))] = L[0]
    if hdrE3 is not None and len(D3) != hdrE3: C['E3_hdr_fail'] += 1
    # Lemma 1 and Lemma 2 on 7-subsets
    sets7 = list(itertools.combinations(E, 7)) if full7 else [tuple(sorted(random.sample(E, 7))) for _ in range(n7)]
    for E7 in sets7:
        C['L1_sets'] += 1
        o = S.cyc_order(E7)
        if o is None: C['L1_fail'] += 1; continue
        for p, q in itertools.combinations(E7, 2):
            C['L2_edges'] += 1
            L = S.deg3_links(p, q, E7)
            i = o.index(p); j = o.index(q)
            if (j - i) % 7 == 2: exp = [frozenset({o[(i - 1) % 7], o[(i + 1) % 7], o[(i + 3) % 7]})]
            elif (i - j) % 7 == 2: exp = [frozenset({o[(j - 1) % 7], o[(j + 1) % 7], o[(j + 3) % 7]})]
            else: exp = []
            if set(L) != set(exp): C['L2_fail'] += 1
    # Corollary 3, Lemma 4 for degree-3 edges of the shape
    for e, L in D3.items():
        k, kp = sorted(e); rest = [p for p in E if p not in e and p not in L]
        for p, q in itertools.combinations(rest, 2):
            S7 = [k, kp] + sorted(L) + [p, q]
            o = S.cyc_order(S7); C['C3'] += 1
            ok = o is not None and dist(o, k, kp) == 2
            if ok:
                i, j = o.index(k), o.index(kp)
                mid = o[(i + 1) % 7] if (j - i) % 7 == 2 else o[(i - 1) % 7]
                outer = {o[(i - 1) % 7], o[(i + 1) % 7], o[(j - 1) % 7], o[(j + 1) % 7]} - {mid}
                ok = mid in L and outer == set(L) - {mid}
            if not ok: C['C3_fail'] += 1
            K = sorted(L) + [p, q]; Pk, Pkp = S.P(k, K), S.P(kp, K); C['L4'] += 1
            if not (len(Pk & L) == 1 and len(Pkp & L) == 1 and not (Pk & Pkp)): C['L4_fail'] += 1
    # Lemma 5 (random)
    for _ in range(200):
        s, sp, *K = random.sample(E, 7)
        o = S.cyc_order([s, sp] + K); d = dist(o, s, sp)
        I = len(S.P(s, K) & S.P(sp, K)); C['L5'] += 1
        if {1: 2, 2: 0, 3: 1}[d] != I: C['L5_fail'] += 1
        if (I == 0) != bool(S.deg3_links(s, sp, [s, sp] + K)): C['L5_fail'] += 1
    # Lemma 6 and R2: all pairs vu|xyz, vw|xyz' sharing two link corners
    by_v = {}
    for e, L in D3.items():
        for v in e:
            (u,) = e - {v}; by_v.setdefault(v, []).append((u, L))
    for v, lst in by_v.items():
        for (u, L1), (w, L2) in itertools.permutations(lst, 2):
            sh = L1 & L2
            if len(sh) != 2: continue
            C['R2pairs'] += 1
            if frozenset((u, w)) in D3: C['R2_fail'] += 1
            x, y = sorted(sh); (z,) = L1 - sh; (zp,) = L2 - sh
            for n in E:
                if n in (v, u, w, x, y, z, zp): continue
                K = [x, y, z, zp, n]; Pv, Pu, Pw = S.P(v, K), S.P(u, K), S.P(w, K); C['L6'] += 1
                ok = Pv in ({x, n}, {y, n}, {z, zp})
                if Pv == {z, zp}: ok = ok and n in Pu and n in Pw
                else: ok = ok and zp in Pu and z in Pw
                ok = ok and bool(Pu & Pw) and not S.deg3_links(u, w, [u, w] + K)
                if not ok: C['L6_fail'] += 1
    # E8 lemma on 8-subsets
    sets8 = list(itertools.combinations(E, 8)) if full7 else [tuple(sorted(random.sample(E, 8))) for _ in range(n8)]
    for N in sets8:
        C['E8_sets'] += 1
        for k, kp in itertools.combinations(N, 2):
            for L in S.deg3_links(k, kp, N):
                for tau in L:
                    a, b = sorted(L - {tau})
                    Na = [e for e in N if e != a]; Nb = [e for e in N if e != b]
                    if S.deg3_links(k, kp, Na) or S.deg3_links(k, kp, Nb): continue
                    C['E8_hyp'] += 1
                    J = [e for e in N if e not in (k, kp)]
                    Ja = [e for e in J if e != a]; Jb = [e for e in J if e != b]
                    ok = all(b not in S.P(s, Ja) and a not in S.P(s, Jb) for s in (k, kp)) and \
                         any(not (S.P(s, Ja) & S.P(s, Jb)) for s in (k, kp))
                    if not ok: C['E8_fail'] += 1

if __name__ == '__main__':
    mode = sys.argv[1]; t = time.time()
    if mode == 'nb':
        st, en = int(sys.argv[2]), int(sys.argv[3])
        shapes = load_neighborly('../data/neighborly10_4inscribed.txt')[st:en]
        for i, pts in shapes: test_shape(Shape(pts), full7=True)
    else:
        for f in sorted(glob.glob('../data/E3_V[0-9]*.txt')):
            if 'map' in f: continue
            hdr = open(f).readline(); m = re.search(r'exactly 3 tetrahedra: (\d+)', hdr)
            pts = load_int(f); S = Shape(pts)
            test_shape(S, hdrE3=int(m.group(1)), full7=False, n7=int(sys.argv[2]) if len(sys.argv) > 2 else 300,
                       n8=int(sys.argv[3]) if len(sys.argv) > 3 else 60)
            print(f, 'V', S.V, 'done', round(time.time() - t), 's', flush=True)
    print(mode, sys.argv[2:], C, round(time.time() - t), 's')
