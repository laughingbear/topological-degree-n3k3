"""P361 library-free exact check of the F* counterexamples Z_k.  Usage: check_z.py out/Zprimal_N14.json [...]
For each file: (1) builds the real path g_l = (-1)^l (1 - t^2, 2t, 1 + t^2), t = p(l) + 1, p(l) = l+1 (l even) / l-1 (l odd)
   [= (-1)^l (y, 1) scaled, y = rational points of the unit circle in angular order]; checks every 3x3 minor is nonzero (generic);
(2) computes its Gale complex exactly (facet = complement of a 4-set Q with 0 in int conv g_Q, via integer determinants) and checks it
   equals the stored facet list; (3) closed orientable pseudomanifold, own BFS orientation iota; (4) for every F* face (complement a window
   of 6 consecutive labels, or {0,1,2} u {b-1,b,b+1} / {a-1,a,a+1} u {N-3,N-2,N-1} with gap >= 5) computes the facet cycle and checks every
   cyclically ordered 4-subset q: |eta_q1 - eta_q2 + eta_q3 - eta_q4| <= 2, exactly; |eta| <= 1; (5) objective sum_H iota eta, exact.
Since the constraints are symmetric under eta -> -eta, |objective| is a lower bound for the F* LP value; F* claims it is <= k^2."""
import sys, json, itertools, collections
from fractions import Fraction as Fr
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def bl(x, N): return [v for v in range(N) if x >> v & 1]
for fn in sys.argv[1:]:
    D = json.load(open(fn)); N = D['N']; k = (N - 2) // 2; ALL = (1 << N) - 1; out = {}
    p = [l + 1 if l % 2 == 0 else l - 1 for l in range(N)]
    g = [tuple((-1) ** l * x for x in (1 - (p[l] + 1) ** 2, 2 * (p[l] + 1), 1 + (p[l] + 1) ** 2)) for l in range(N)]
    out['generic'] = all(det3(g[a], g[b], g[c]) != 0 for a, b, c in itertools.combinations(range(N), 3))
    fac = set()
    for Q in itertools.combinations(range(N), 4):
        a, b, c, d = (g[x] for x in Q)
        s = [det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c)]
        if all(x > 0 for x in s) or all(x < 0 for x in s): fac.add(ALL ^ sum(1 << x for x in Q))
    fl = sorted(fac); out['complex = stored'] = (fl == sorted(D['facets']))
    stored_idx = {F: t for t, F in enumerate(D['facets'])}; eta = {F: Fr(D['eta'][stored_idx[F]]) for F in fl}
    ridges = collections.defaultdict(list)
    for t, F in enumerate(fl):
        for v in bl(F, N): ridges[F ^ (1 << v)].append(t)
    out['pseudomanifold'] = all(len(x) == 2 for x in ridges.values())
    sig = [0] * len(fl); sig[0] = 1; st = [0]; ok = True
    while st:
        t = st.pop(); F = fl[t]; pf = bl(F, N)
        for pp, v in enumerate(pf):
            R = F ^ (1 << v); u = [x for x in ridges[R] if x != t][0]; w = bl(fl[u] ^ R, N)[0]; pu = bl(fl[u], N).index(w)
            s = -sig[t] * (-1) ** (pp + pu)
            if sig[u] == 0: sig[u] = s; st.append(u)
            elif sig[u] != s: ok = False
    out['orientable'] = ok
    H = {ALL ^ ((1 << (i - 1)) | (1 << i) | (1 << (j - 1)) | (1 << j)): (i, j) for i in range(1, N) for j in range(i + 2, N)}
    faces = []
    for a in range(1, N - 1):
        for b in range(a + 3, N - 1):
            if b == a + 3 or ((a == 1 or b == N - 2) and b - a >= 5): faces.append((a - 1, a, a + 1, b - 1, b, b + 1))
    nq = 0; worst = Fr(0); single = True
    for T in faces:
        E = ALL
        for v in T: E ^= 1 << v
        around = [t for t, F in enumerate(fl) if F & E == E]
        if not around: continue
        cyc = [around[0]]
        while True:
            cur = cyc[-1]; nxt = None
            for v in bl(fl[cur] ^ E, N):
                u = [x for x in ridges[fl[cur] ^ (1 << v)] if x != cur][0]
                if len(cyc) == 1 or u != cyc[-2]: nxt = u; break
            if nxt == cyc[0]: break
            cyc.append(nxt)
        if sorted(cyc) != sorted(around): single = False
        for q in itertools.combinations(cyc, 4):
            a4 = sum((-1) ** s * eta[fl[t]] for s, t in enumerate(q)); nq += 1; worst = max(worst, abs(a4))
    out['face links single cycles'] = single
    out['|eta| <= 1'] = all(abs(x) <= 1 for x in eta.values())
    out['all F* 4-term relations |a_q| <= 2'] = worst <= 2
    U = sum(1 for F in fl if F in H); obj = sum(sig[t] * eta[F] for t, F in enumerate(fl) if F in H)
    print(f'{fn}: N {N} (V = {N+1}) k^2 {k*k} U {U} facets {len(fl)} F*-faces {len(faces)} relations checked {nq} max|a_q| {worst}')
    print('   checks:', out); print(f'   |objective| = {abs(obj)}  > k^2 = {k*k}: {abs(obj) > k*k}')
