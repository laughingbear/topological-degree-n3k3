"""P371: is the sign law universal?  For every parity face f, every cyclically ordered 4-subset of its cycle (alternating coefficients)
containing at least one crossing H-facet (tile pair or singleton) whose H-coefficients are eps*iota for one eps, and every shared
non-H facet Q (X or Y) in it:  sign law  eps*coef(Q) = -D_Q (f lower) / +D_Q (f upper),
D_Q = sgn det(g_{b-1},g_b,g_{b+1}) for X (faces share b), sgn det(g_{a-1},g_a,g_{a+1}) for Y (faces share a).
Failures are classified by whether Q's two relation-neighbours (cyclically within the 4) are H-facets and whether those H-facets'
edges touch Q's edge in the face (share a vertex).  Exact (reflib8), no scipy.
usage: python3 lawall371.py OUT.log FILE [FILE ...] [--every n] [--max n]"""
import sys, os, json, itertools, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R
args = sys.argv[1:]
every, mx = 1, 10**9
if '--every' in args:
    i = args.index('--every'); every = int(args[i + 1]); del args[i:i + 2]
if '--max' in args:
    i = args.index('--max'); mx = int(args[i + 1]); del args[i:i + 2]
out, files = args[0], args[1:]
tal = collections.Counter(); ex = []
seen = set(); n = 0
for fn in files:
    D0 = json.load(open(fn))
    if isinstance(D0, dict):
        D0 = D0.get('states') or D0.get('tight') or []
    for idx, r in enumerate(D0):
        if idx % every or n >= mx:
            continue
        key = json.dumps(r['g'])
        if key in seen:
            continue
        seen.add(key); n += 1
        g = [tuple(Fr(x) for x in v) for v in r['g']]
        N = len(g); k = (N - 2) // 2
        cp = R.crossing_pairs(g)
        Hm = {R.S(*p): R.iota(g, *p) for p in cp}
        faces = R.parity_faces(k)
        cyc, cycE = {}, {}
        for f in faces:
            T = R.T_of(*f); E = R.cycle_from_path(g, T)
            cycE[f] = E; cyc[f] = [R.Qmask_of_edge(T, e) for e in E]
        owners = collections.defaultdict(list)
        for f, c in cyc.items():
            for Q in c:
                owners[Q].append(f)
        for f in faces:
            c = cyc[f]; E = cycE[f]; m = len(c)
            for sub in itertools.combinations(range(m), 4):
                Qs = [c[i] for i in sub]
                Hs = [Q for Q in Qs if Q in Hm]
                sh = [Q for Q in Qs if Q not in Hm and len(owners[Q]) == 2]
                if not Hs or not sh:
                    continue
                coef = {Q: (-1) ** p for p, Q in enumerate(Qs)}
                rat = {coef[Q] * Hm[Q] for Q in Hs}
                if len(rat) != 1:
                    tal['inconsistent relations (skipped)'] += 1
                    continue
                eps = rat.pop()
                for Q in sh:
                    f1, f2 = owners[Q]
                    if f1[1] == f2[1]:
                        b = f1[1]; Dq = R.sgn(R.det3(g[b - 1], g[b], g[b + 1])); lower = min(f1, f2); kind = 'X'
                    else:
                        a = f1[0]; Dq = R.sgn(R.det3(g[a - 1], g[a], g[a + 1])); lower = min(f1, f2, key=lambda x: x[1]); kind = 'Y'
                    pred = -Dq if f == lower else Dq
                    ok = eps * coef[Q] == pred
                    p = Qs.index(Q)
                    nb = [Qs[(p - 1) % 4], Qs[(p + 1) % 4]]
                    eQ = set(E[c.index(Q)])
                    touchH = [x for x in nb if x in Hm and set(E[c.index(x)]) & eQ]
                    cls = 'neighbour H touching Q' if touchH else ('neighbour H (not touching)' if any(x in Hm for x in nb) else 'no H neighbour')
                    tal['%s %s: %s' % (cls, 'OK' if ok else 'FAIL', kind)] += 1
                    if not ok and len(ex) < 6:
                        ex.append('V=%d face %s rel %s Q=%s cls=%s' % (N + 1, f, [R.bits(x) for x in Qs], R.bits(Q), cls))
with open(out, 'w') as fh:
    fh.write('states %d\n' % n)
    for kk in sorted(tal):
        fh.write('%s %d\n' % (kk, tal[kk]))
    fh.write('\n'.join(ex) + '\n')
print(open(out).read())
