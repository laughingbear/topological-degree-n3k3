"""P412 POST-HOC PH5: solver-free exact Phi_H (and Phi_G) by branch and bound over m = iota*eta in {+1,-1}^U (integers only), to check the
MILP values of famH412.py, and the gap to the stored exact Phi_true.  Structure (crossing pairs, cells, cyclic orders) from famH412.hstruct
logic re-implemented here independently (all 6-subsets scanned).   usage (cwd math-lab/): python p412/exactH412.py TAG json exactglob [i0 ...]"""
import sys, json, glob, itertools, time
from fractions import Fraction as Fr
TAG, fn, exg = sys.argv[1], sys.argv[2], sys.argv[3]; idx = list(map(int, sys.argv[4:]))
L = open('p412/out/exactH412_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); L.write(s + '\n'); L.flush()
log('# command: python p412/exactH412.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')
def det(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def struct(G):
    N = len(G); pos = set()
    for S in itertools.combinations(range(N), 4):
        a, b, c, e = (G[x] for x in S); dp = (det(b, c, e), -det(a, c, e), det(a, b, e), -det(a, b, c)); assert all(x != 0 for x in dp)
        if all(x > 0 for x in dp) or all(x < 0 for x in dp): pos.add(S)
    H = {}
    for i in range(1, N):
        for j in range(i + 2, N):
            S = (i - 1, i, j - 1, j)
            if S in pos: H[S] = -1 if det(G[S[1]], G[S[2]], G[S[3]]) > 0 else 1
    cells = []
    for T in itertools.combinations(range(N), 6):
        if sum(1 for S in H if set(S) <= set(T)) < 4: continue
        subs = [S for S in itertools.combinations(T, 4) if S in pos]; comp = {S: set(T) - set(S) for S in subs}
        order = [subs[0]]; cur = max(comp[subs[0]])
        while len(order) < len(subs):
            nx = [S for S in subs if S not in order and cur in comp[S]]; assert len(nx) == 1; order.append(nx[0]); cur = (comp[nx[0]] - {cur}).pop()
        assert cur in comp[subs[0]]
        typ = ''.join('1' if T[t + 1] == T[t] + 1 else '-' for t in range(5)); cells.append((typ, [S for S in order if S in H]))
    return H, cells
def bb(H, cells):
    Ss = sorted(H); ix = {S: q for q, S in enumerate(Ss)}; U = len(Ss); io = [H[S] for S in Ss]
    cl = [[ix[S] for S in c] for c in cells]; last = {}
    for c in cl: last.setdefault(max(c), []).append(c)
    best = [-10 ** 9]; m = [0] * U
    def ok(q):
        for c in last.get(q, ()):
            e = [m[x] * io[x] for x in c]
            if sum(e[t] != e[(t + 1) % len(e)] for t in range(len(e))) > 2: return False
        return True
    def rec(q, tot):
        if tot + (U - q) <= best[0]: return
        if q == U: best[0] = tot; return
        for v in (1, -1):
            m[q] = v
            if ok(q): rec(q + 1, tot + v)
        m[q] = 0
    rec(0, 0); return best[0]
S = json.load(open(fn)); ex = {}
for f in glob.glob(exg):
    for r in json.load(open(f)): ex[r['n']] = r
rows = []
for q in (idx or range(len(S))):
    G = [tuple(Fr(float.fromhex(z)) for z in row) for row in S[q]['g']]; N = len(G); k = (N - 2) // 2; t0 = time.time(); H, cells = struct(G)
    pH = bb(H, [c for _, c in cells]); pG = bb(H, [c for t, c in cells if t == '11-11']); pt = ex.get(q, {}).get('phi')
    rows.append((q, k, len(H), pH, pG, pt))
    log('%s#%d: k %d U %d | exact Phi_H %d | exact Phi_G (grid cells only) %d | Phi_true (stored exact) %s | k^2 %d | %.1f s' % (fn.split('/')[-1], q, k, len(H), pH, pG, pt, k * k, time.time() - t0))
import collections
log('SUMMARY %s: %d paths | Phi_H > k^2 on %d | Phi_G > k^2 on %d %s | Phi_H - Phi_true: %s | Phi_G - Phi_H: %s' % (TAG, len(rows), sum(r[3] > r[1] ** 2 for r in rows), sum(r[4] > r[1] ** 2 for r in rows),
    [r[0] for r in rows if r[4] > r[1] ** 2], sorted(collections.Counter(r[3] - r[5] for r in rows if r[5] is not None).items()), sorted(collections.Counter(r[4] - r[3] for r in rows).items())))
json.dump(rows, open('p412/out/exactH412_%s.json' % TAG, 'w'))
