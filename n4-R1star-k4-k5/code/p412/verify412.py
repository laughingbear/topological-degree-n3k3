"""P412: solver-free re-verification of a (V1)/(V2) witness.  OWN code, nothing imported from del412/edgecore.
usage (cwd math-lab/): python p412/verify412.py TAG json index     (entry needs 'g' (hex floats) and 'D1_eta' or 'D2_eta')
Recomputes from Fractions: positive 4-sets, iota, all cell cycles (as cyclic orders of the positive 4-subsets of each 6-set, built from the
polygon of complements), checks <= 2 sign changes on each, then D_l = X(gamma) - X(gamma minus l) for every l (and pairs l, l+1)."""
import sys, json, itertools
from fractions import Fraction as Fr
TAG, fn, q = sys.argv[1], sys.argv[2], int(sys.argv[3])
L = open('p412/out/verify412_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s); L.write(s + '\n')
log('# command: python p412/verify412.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')
d = json.load(open(fn))[q]; G = [tuple(Fr(float.fromhex(z)) for z in row) for row in d['g']]; N = len(G); n = N - 1
def det(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def positive(S):
    a, b, c, e = (G[x] for x in S); dep = (det(b, c, e), -det(a, c, e), det(a, b, e), -det(a, b, c)); assert all(x != 0 for x in dep)
    return all(x > 0 for x in dep) or all(x < 0 for x in dep)
pos = [S for S in itertools.combinations(range(N), 4) if positive(S)]; posset = set(pos)
def X(vs, eta):
    tot = 0; terms = []
    for i in range(1, len(vs)):
        for j in range(i + 2, len(vs)):
            S = (vs[i-1], vs[i], vs[j-1], vs[j])
            if S in posset:
                io = -1 if det(G[S[1]], G[S[2]], G[S[3]]) > 0 else 1; tot += io * eta[S]; terms.append((S, io, eta[S]))
    return tot, terms
for key in ('D1_eta', 'D2_eta'):
    if key not in d: continue
    eta = {tuple(map(int, s.split(','))): e for s, e in d[key].items()}; assert set(eta) == posset, 'eta is not defined on exactly the positive 4-sets'
    worst = 0; ncyc = 0
    for T in itertools.combinations(range(N), 6):
        subs = [S for S in itertools.combinations(T, 4) if S in posset]
        if not subs: continue
        comp = {S: tuple(sorted(set(T) - set(S))) for S in subs}; order = [subs[0]]; cur = comp[subs[0]][1]
        while True:
            nx = [S for S in subs if S not in order and cur in comp[S]]
            if not nx: break
            assert len(nx) == 1; order.append(nx[0]); c = comp[nx[0]]; cur = c[0] if c[1] == cur else c[1]
        assert len(order) == len(subs) and cur == comp[subs[0]][0], 'not one closed cycle'
        ch = sum(eta[order[t]] != eta[order[(t+1) % len(order)]] for t in range(len(order))); worst = max(worst, ch); ncyc += 1
    full = list(range(N)); X0, terms = X(full, eta)
    if key == 'D1_eta':
        Ds = [X0 - X(full[:l] + full[l+1:], eta)[0] for l in range(N)]; bud = (n - 1) // 2
    else:
        Ds = [X0 - X(full[:l] + full[l+2:], eta)[0] for l in range(N - 1)]; bud = n - 2
    log('%s[%d] %s: N %d, %d positive 4-sets, U %d, %d cells, max sign changes on a cell %d (edge rule %s) | X(eta) = %d | D = %s | min %d vs budget %d -> %s'
        % (fn, q, key, N, len(pos), len(terms), ncyc, worst, 'OK' if worst <= 2 else 'VIOLATED', X0, Ds, min(Ds), bud, 'VIOLATION VERIFIED' if (worst <= 2 and min(Ds) > bud) else 'no violation'))
    log('  crossing pairs (i,j): iota, eta = ' + ' '.join('(%d,%d):%+d,%+d' % (S[1], S[3], io, e) for S, io, e in terms))
log('  g (exact binary floats): ' + json.dumps(d['g']))
