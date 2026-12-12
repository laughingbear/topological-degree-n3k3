"""P387 features: the 15-bit facet pattern of every (row triangle s, antipodal column triangle t) pair, s,t = 1..k.
Positions: T = T_of(2s-1, 2t) = (2s-2, 2s-1, 2s, 2t-1, 2t, 2t+1); bit e (pair of positions) = [T - e crosses] (rlib10.crossing).
Regions: U (t >= s+1; W if t = s+1 else B), L (t <= s-2), D0 (t = s), D1 (t = s-1; one crossing bit each).
Feature key = region | kind | boundary flags (s==1, s==k, t==1, t==k) | pattern.  Also b = n3iso - n1 - 2 n0, sum_B (c - 2), sum_B c
computed from the patterns and checked against p385/face385.py.
usage: python3 pat387.py STATES.json OUT.json LOG [KILLWALK.json] [NRAND] [--rich]
--rich: diagonal pairs carry their full normalised 4-sign pattern; adds the transition totals T_row, T_col and closing terms."""
import sys, os, json, itertools, collections, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p385'))
import face385 as F
W = F.W; L = W.L
E15 = list(itertools.combinations(range(6), 2))
HB = [E15.index(e) for e in [(2, 5), (2, 3), (0, 5), (0, 3)]]
PB = {nm: E15.index(e) for e, nm in [((0, 1), 'Xlo'), ((1, 2), 'Xup'), ((3, 4), 'Ylo'), ((4, 5), 'Yup')]}
RICH = '--rich' in sys.argv
def inside(chi, x, a, b, c):
    """-g_x inside the spherical triangle (g_a, g_b, g_c): -g_x = positive combination, i.e. chi(x,b,c) = chi(a,x,c) = chi(a,b,x) = -chi(a,b,c)"""
    if x in (a, b, c): return False
    s = -chi(a, b, c)
    return chi(x, b, c) == s and chi(a, x, c) == s and chi(a, b, x) == s
def transitions(chi, k):
    N = 2 * k + 2; tr = 0; cl = 0
    for tri in [(2 * s - 2, 2 * s - 1, 2 * s) for s in range(1, k + 1)] + [(2 * t - 1, 2 * t, 2 * t + 1) for t in range(1, k + 1)]:
        ins = [inside(chi, j, *tri) for j in range(N)]
        tr += sum(ins[j] != ins[j + 1] for j in range(N - 1)); cl += ins[N - 1] != ins[0]
    return tr, cl
def feats(chi, k):
    cnt = collections.Counter(); n = collections.Counter(); n3iso = 0; sc = 0
    if RICH:
        N = 2 * k + 2; tr_r = tr_c = cl_r = cl_c = 0
        for s in range(1, k + 1):
            a, b, c = 2 * s - 2, 2 * s - 1, 2 * s
            ins = [inside(chi, j, a, b, c) for j in range(N)]
            tr_r += sum(ins[j] != ins[j + 1] for j in range(N - 1)); cl_r += ins[N - 1] != ins[0]
        for t in range(1, k + 1):
            a, b, c = 2 * t - 1, 2 * t, 2 * t + 1
            ins = [inside(chi, j, a, b, c) for j in range(N)]
            tr_c += sum(ins[j] != ins[j + 1] for j in range(N - 1)); cl_c += ins[N - 1] != ins[0]
        cnt['T_row'] = tr_r; cnt['T_col'] = tr_c; cnt['T_rowclose'] = cl_r; cnt['T_colclose'] = cl_c
    for s in range(1, k + 1):
        for t in range(1, k + 1):
            fl = '%d%d%d%d' % (s == 1, s == k, t == 1, t == k)
            if t in (s, s - 1):
                lab = sorted(set(L.T_of(2 * s - 1, 2 * t)))
                if RICH:
                    a, b, c, dd = lab; sg = (chi(b, c, dd), chi(a, c, dd), chi(a, b, dd), chi(a, b, c)); f0 = sg[0]
                    cnt['D%d|%s|%s' % (s - t, fl, ''.join('+' if x * f0 > 0 else '-' for x in sg))] += 1
                elif L.crossing(chi, lab): cnt['D%d|%s' % (s - t, fl)] += 1
                continue
            T = L.T_of(2 * s - 1, 2 * t)
            pat = ''.join('1' if L.crossing(chi, [T[x] for x in range(6) if x not in e]) else '0' for e in E15)
            if t >= s + 1:
                kind = 'W' if t == s + 1 else 'B'
                cnt['U%s|%s|%s' % (kind, fl, pat)] += 1
                if kind == 'B':
                    c = sum(pat[i] == '1' for i in HB); n[c] += 1; sc += c
                    shared = [nm for nm, i in PB.items() if pat[i] == '1' and not (nm == 'Xup' and s == 1) and not (nm == 'Ylo' and t == k)]
                    if c == 3 and not shared: n3iso += 1
            else:
                cnt['L|%s|%s' % (fl, pat)] += 1
    return cnt, dict(n=dict(n), n3iso=n3iso, b=n3iso - n.get(1, 0) - 2 * n.get(0, 0), sumc=sc, nB=sum(n.values()))
def ref(vec, N, tix):
    fc = F.Face(vec, N, tix); A = fc.A; n = collections.Counter(); iso = 0
    for f in fc.blocks:
        c = A[f]['c']; n[c] += 1
        if c == 3 and not any(Q is not None for Q in A[f]['ports'].values()): iso += 1
    eR = sum(fc.c0[('R', r)] - len(fc.runs[r]) for r in range(len(fc.runs)))
    return dict(b=iso - n[1] - 2 * n[0], n3iso=iso, U0=fc.U0, eR=int(eR))
if __name__ == '__main__':
    av = [x for x in sys.argv if x != '--rich']
    stf, outj, logf = av[1:4]; kwf = av[4] if len(av) > 4 else None; NR = int(av[5]) if len(av) > 5 else 0
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); t0 = time.time()
    rows = []; TIX = {}; bad = 0
    def add(src, vec, N):
        global bad
        tix = TIX.setdefault(N, W.tix_of(N)); chi = W.FastChi(N, vec, tix); k = (N - 2) // 2
        cnt, q = feats(chi, k); r = ref(vec, N, tix)
        if r['b'] != q['b'] or r['n3iso'] != q['n3iso']: bad += 1
        rows.append(dict(src=src, N=N, k=k, feat=dict(cnt), U0=r['U0'], eR=r['eR'], **q))
    for row in json.load(open(stf))['kept']:
        add('census', np.array(row['chi'], dtype=np.int8), row['N'])
    log.write('census %d states, pattern-vs-face385 mismatches %d (%.0fs)\n' % (len(rows), bad, time.time() - t0)); log.flush()
    if kwf:
        wk = json.load(open(kwf)); seen = set()
        for x in wk['kills']:
            v = tuple(x['vec'])
            if v not in seen: seen.add(v); add('kill', np.array(x['vec'], dtype=np.int8), wk['N'])
    rng = np.random.default_rng(387); nr = 0
    while nr < NR:
        N = int(rng.choice([12, 14, 16])); g = rng.normal(size=(N, 3))
        v = W.chi_vec_from_coords(g, TIX.setdefault(N, W.tix_of(N)))
        if v is None: continue
        add('random', v, N); nr += 1
    tal = collections.Counter((r['src']) for r in rows)
    keys = collections.Counter(kk for r in rows for kk in r['feat'])
    log.write('rows by source %s; mismatches total %d; distinct features %d (census only %d)\n' % (dict(tal), bad, len(keys),
              len({kk for r in rows if r['src'] == 'census' for kk in r['feat']})))
    log.write('elapsed %.0f s\n' % (time.time() - t0)); log.close()
    json.dump(dict(argv=sys.argv, rows=rows), open(outj, 'w')); print(open(logf).read())
