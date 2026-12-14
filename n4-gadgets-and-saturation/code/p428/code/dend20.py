"""ref20 (D-end) checks with EXACT LP values (own code).
For a chirotope g on N labels (n = N-1): Phi(g) = max_Q X; left minor gL = g on labels 2..N-1, right minor gR = g on 0..N-3 (relabelled,
order kept); dL = Phi(g) - Phi(gL), dR = Phi(g) - Phi(gR); (D-end) at e: d_e <= n-2.
Also a_e (crossing pairs through the two end arcs: i <= 2 for L, j >= n-1 for R) and the LOCAL LP value
l_e = max over Q(g) of sum_{end pairs} iota*eta.  Facts used/tested: d_e <= l_e <= a_e (restriction argument, see report).
All values exact (dual certificate == exact primal point); if not, rigorous bounds are used (d_e upper = Phi_ub(g) - Phi_lb(minor)).
usage: python3 dend20.py masks N FILE.jsonl tag    (masks taken from records' 'masks' lists, e.g. hard20 SAVE_MASKS output)
       python3 dend20.py caseB N tag [cap]          (SAT: every chirotope with U > B(n), aL >= n-1 and aR >= n-1)
       python3 dend20.py all N Umin tag             (SAT: every chirotope with U >= Umin)
-> ../out/dend20_<tag>.jsonl (one line per chirotope) and a summary on stdout."""
import sys, json, time, itertools, collections
from fractions import Fraction as Fr
from om20 import Struct, Bn, bit
import lp20
def minor(m, labels):
    r = 0
    for x, y, z in itertools.combinations(range(len(labels)), 3):
        a, b, c = labels[x], labels[y], labels[z]
        if (m >> bit(a, b, c)) & 1: r |= 1 << bit(x, y, z)
    return r
def phi(Nn, m):
    st = Struct(Nn, m); b, v, _, lo = lp20.solve(st, full=True)
    return b, (v if v is not None else lo), v is not None, st
def analyse(N, m):
    n = N - 1
    ub, lb, ex, st = phi(N, m)
    ubL, lbL, exL, _ = phi(N - 2, minor(m, list(range(2, N))))
    ubR, lbR, exR, _ = phi(N - 2, minor(m, list(range(0, N - 2))))
    T = [(S[1], S[3]) for S in st.iota]
    endL = {S: io for S, io in st.iota.items() if S[1] <= 2}; endR = {S: io for S, io in st.iota.items() if S[3] >= n - 1}
    lL = lp20.solve(st, obj=endL)[0] if endL else Fr(0); lR = lp20.solve(st, obj=endR)[0] if endR else Fr(0)
    aL, aR = len(endL), len(endR)
    r = dict(mask=hex(m), U=len(T), phi=str(ub), exact=ex and exL and exR, dL=str(ub - lbL), dR=str(ub - lbR), aL=aL, aR=aR,
             lL=str(lL), lR=str(lR), bL=band_blocks(T, 'L', n), bR=band_blocks(T, 'R', n))
    if EXTRA:   # other deletions: vertex 0, vertex n, both outer vertices {0, n}
        u0, l0, e0, _ = phi(N - 1, minor(m, list(range(1, N)))); un, ln_, en, _ = phi(N - 1, minor(m, list(range(0, N - 1))))
        uM, lM, eM, _ = phi(N - 2, minor(m, list(range(1, N - 1))))
        r.update(d0=str(ub - l0), dn=str(ub - ln_), dM=str(ub - lM), exact=r['exact'] and e0 and en and eM)
    return r
def band_blocks(T, side, n):
    """max number of disjoint full 2x2 blocks (Lemma G, j >= i+3) all of whose pairs are end pairs of this side."""
    S = set(T)
    if side == 'L': cand = [j for j in range(4, n) if {(1, j), (2, j), (1, j + 1), (2, j + 1)} <= S]
    else: cand = [i for i in range(1, n - 3) if {(i, n - 1), (i + 1, n - 1), (i, n), (i + 1, n)} <= S]
    cnt, last = 0, -10
    for x in cand:                       # blocks along a 2-wide band: greedy on consecutive starts is optimal
        if x >= last + 2: cnt += 1; last = x
    return cnt
EXTRA = __import__('os').environ.get('EXTRA') == '1'
def summarize(N, recs, tag):
    n = N - 1; t = n - 2; c = collections.Counter(); hist = collections.Counter(); worst = None
    for r in recs:
        dL, dR, lL, lR = Fr(r['dL']), Fr(r['dR']), Fr(r['lL']), Fr(r['lR']); aL, aR = r['aL'], r['aR']
        assert dL <= lL <= aL and dR <= lR <= aR, ('d <= l <= a violated', r)
        wL, wR = dL <= t, dR <= t
        small = ['L'] if aL < aR else ['R'] if aR < aL else ['L', 'R']
        c['chirotopes'] += 1; c['exact'] += r['exact']
        c['Dend_some'] += wL or wR; c['Dend_both'] += wL and wR; c['left_works'] += wL
        c['Rsmall_all_chosen_work'] += all({'L': wL, 'R': wR}[e] for e in small)
        c['Rsmall_some_chosen_works'] += any({'L': wL, 'R': wR}[e] for e in small)
        c['caseB(min a >= n-1)'] += min(aL, aR) >= n - 1
        c['local_ok_at_some_small_end'] += any({'L': lL, 'R': lR}[e] <= t for e in small)
        c['local_ok_at_some_end'] += (lL <= t or lR <= t)
        c['zero_margin_one_end'] += (dL == t or dR == t)
        c['band_trivial(min a-2b <= n-2)'] += min(aL - 2 * r['bL'], aR - 2 * r['bR']) <= t
        if 'd0' in r:
            h1 = (n - 1) // 2          # B(n) - B(n-1) = ceil((n-2)/2)
            c['D1(one outer vertex, budget %d)' % h1] += min(Fr(r['d0']), Fr(r['dn'])) <= h1
            c['Dmixed(delete 0 and n)'] += Fr(r['dM']) <= t
            c['some of L,R,mixed'] += min(dL, dR, Fr(r['dM'])) <= t
        mn = min(dL, dR); hist[str(mn)] += 1
        if worst is None or mn > worst[0]: worst = (mn, r['mask'])
    print('%s N=%d: ' % (tag, N) + ', '.join('%s %d' % kv for kv in c.items()))
    print('  largest min(dL,dR) %s (chi %s); n-2 = %d; histogram of min(dL,dR): %s' % (worst[0], worst[1], t, ', '.join('%s:%d' % kv for kv in sorted(hist.items(), key=lambda kv: Fr(kv[0])))))
    return c
if __name__ == '__main__':
    mode = sys.argv[1]; N = int(sys.argv[2]); n = N - 1; B = Bn(n); t0 = time.time()
    if mode == 'masks':
        tag = sys.argv[4]; ms = [int(x, 16) for l in open(sys.argv[3]) for x in json.loads(l)['masks']]
    else:
        from pysat.solvers import Solver
        from enc20 import Enc
        e = Enc(N); out = e.totalizer()
        def tot(lits):
            ys, e.ys = e.ys, lits; o = e.totalizer(); e.ys = ys; return o
        if mode == 'caseB':
            tag = sys.argv[3]
            oL = tot([e.y[p] for p in e.P if p[0] <= 2]); oR = tot([e.y[p] for p in e.P if p[1] >= n - 1])
            extra = [[out[B]], [oL[n - 2]], [oR[n - 2]]]       # U >= B+1, aL >= n-1, aR >= n-1
        else:
            tag = sys.argv[4]; extra = [[out[int(sys.argv[3]) - 1]]]
        s = Solver(name='cadical195', bootstrap_with=e.cl + extra); ms = []
        while s.solve():
            M = s.get_model(); ms.append(e.mask(M)); s.add_clause([-v if M[v - 1] > 0 else v for v in range(1, e.nt + 1)])
        s.delete(); print('%s: enumerated %d chirotopes (%.0fs)' % (tag, len(ms), time.time() - t0), flush=True)
    f = open('../out/dend20_%s.jsonl' % tag, 'w'); recs = []
    for m in ms:
        r = analyse(N, m); recs.append(r); f.write(json.dumps(r) + '\n')
    f.close(); summarize(N, recs, tag); print('  %.0fs' % (time.time() - t0))
