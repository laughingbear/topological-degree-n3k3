
"""P417 PH3 (POST-HOC): LP relaxation of the edge rule.  eta in [-1,1]^P; for every cell and every 4 members p<q<r<s in cyclic order:
|eta_p - eta_q + eta_r - eta_s| <= 2.  Floating point (HiGHS): evidence only.
usage: python lp417.py STARTS.json EQFILE SAMPLEFILE LOG"""
import sys, os, json, itertools, random, collections
MY = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, MY); sys.path.insert(0, os.path.join(MY, '..', 'ref17'))
from core17 import Chi, crossing, all_cells, thmC_G
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
def chi_from_str(N, s): return Chi(N, {t: (1 if s[q] == '+' else -1) for q, t in enumerate(itertools.combinations(range(N), 3))})
def forms2(C, H):
    N = C.N; full = list(range(N)); Fs = []
    for l in range(N - 1):
        Hm, _ = crossing(C, full[:l] + full[l + 2:]); D = dict(H)
        for S, io in Hm.items(): D[S] = D.get(S, 0) - io
        Fs.append({S: v for S, v in D.items() if v != 0})
    return Fs
def lp_system(C):
    pos = sorted(C.positive()); ix = {S: q for q, S in enumerate(pos)}; rows = []
    for T, cyc in all_cells(C).items():
        for quad in itertools.combinations(range(len(cyc)), 4):
            rows.append((T, tuple(cyc[q] for q in quad)))
    A = lil_matrix((2 * len(rows), len(pos)))
    for r, (T, (p, q, rr, s)) in enumerate(rows):
        for S, v in ((p, 1), (q, -1), (rr, 1), (s, -1)): A[2 * r, ix[S]] = v; A[2 * r + 1, ix[S]] = -v
    return pos, ix, rows, A.tocsr()
def lpmax(C, obj, sysm=None):
    pos, ix, rows, A = sysm or lp_system(C)
    if not pos: return 0.0, None, (pos, ix, rows, A)
    c = np.zeros(len(pos))
    for S, v in obj.items(): c[ix[S]] -= v
    if A.shape[0] == 0: return float(np.abs(c).sum()), None, (pos, ix, rows, A)
    res = linprog(c, A_ub=A, b_ub=np.full(A.shape[0], 2.0), bounds=[(-1, 1)] * len(pos), method='highs')
    assert res.status == 0
    return -res.fun, res, (pos, ix, rows, A)
def Bn(n): return sum((j - 1) // 2 for j in range(3, n + 1))
def both(N, s):
    C = chi_from_str(N, s); H, _ = crossing(C); Fs = forms2(C, H); D = dict(Fs[0])
    for S, v in Fs[-1].items(): D[S] = D.get(S, 0) + v
    a, _, sysm = lpmax(C, D); x, _, _ = lpmax(C, H, sysm)
    return a - 2 * (N - 3), x - Bn(N - 1), len(H)
def prefix(s10, N): return ''.join(c for c, t in zip(s10, itertools.combinations(range(10), 3)) if max(t) < N)
def tab_from_mask(N, mask):
    return ''.join('-' if (mask >> (c * (c - 1) * (c - 2) // 6 + b * (b - 1) // 2 + a)) & 1 else '+' for a, b, c in itertools.combinations(range(N), 3))
if __name__ == '__main__':
    STARTS, EQF, SMF, LOGP = sys.argv[1:5]; out = open(LOGP, 'w')
    def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
    P('# cmd: ' + ' '.join(sys.argv))
    def cs_of_G(G):
        C = Chi.from_G(G); return ''.join('+' if C.tab[t] > 0 else '-' for t in itertools.combinations(range(len(G)), 3))
    sets = collections.OrderedDict()
    G = thmC_G(4)
    for N in range(6, 11): sets.setdefault(('thmC', N), []).append(('thmC N%d' % N, cs_of_G(G[:N])))
    sets[('N7 equality (512)', 7)] = [(l.split()[0], tab_from_mask(7, int(l.split()[0][4:], 16))) for l in open(EQF)]
    sm = [l for l in open(SMF)]; random.Random(4173).shuffle(sm)
    sets[('N7 sample', 7)] = [(l.split()[0], tab_from_mask(7, int(l.split()[0][4:], 16))) for l in sm[:2000]]
    S = json.load(open(STARTS))
    for N in (8, 9, 10): sets[('starts', N)] = [('%s[:%d]' % (x['name'], N), prefix(x['chi'], N)) for x in S]
    for (fam, N), items in sets.items():
        ha = collections.Counter(); hx = collections.Counter(); worst_a = worst_x = -99; wa = wx = None
        for name, s in items:
            a, x, U = both(N, s); ha[round(a * 2) / 2 if abs(a * 2 - round(a * 2)) < 1e-6 else round(a, 3)] += 1; hx[round(x * 2) / 2 if abs(x * 2 - round(x * 2)) < 1e-6 else round(x, 3)] += 1
            if a > worst_a: worst_a, wa = a, (name, U)
            if x > worst_x: worst_x, wx = x, (name, U)
        P('%s N %d (%d): max LP(A+Z) - 2(n-2) = %.4f at %s ; max LP(X) - B(n) = %.4f at %s' % (fam, N, len(items), worst_a, wa, worst_x, wx))
        P('    histogram LP(A+Z) - 2(n-2): %s' % dict(sorted(ha.items())[-8:])); P('    histogram LP(X) - B(n): %s' % dict(sorted(hx.items())[-8:]))
