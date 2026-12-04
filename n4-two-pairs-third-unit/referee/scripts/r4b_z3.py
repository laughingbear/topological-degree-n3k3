
# r4b_z3.py -- referee: z3 cross-check of sampled table entries, with a THIRD formulation (boolean formulas, no CNF of mine, no counter):
# brackets are z3 Bools, (R)/GP written with Xor/==, slot values with If, maxima by z3 Solver on integer sums. Instance (25,13), third step.
# usage: r4b_z3.py pkgdir sample.json out.json per_case
import sys, os, json, time, random, itertools
import z3
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import ref2
pk, sample, out, per = sys.argv[1], json.load(open(sys.argv[2])), sys.argv[3], int(sys.argv[4]); rng = random.Random(77)
V, z = 25, 13; U = (0, 1, z, z + 1); Lb = ref2.lab(V, z)
def build(points, edges):
    X = {}
    def var(S):
        S = tuple(sorted(S))
        if S not in X: X[S] = z3.Bool('x_' + '_'.join(map(str, S)))
        return X[S]
    def b(T, N=()):            # boolean "chi^N(T) = +1"
        neg = (ref2.perm_sign(T) == -1) ^ (len(set(T) & set(N)) % 2 == 1); return z3.Not(var(T)) if neg else var(T)
    cons = []
    P = sorted(points)
    for Q in itertools.combinations(P, 5):
        if set(Q) & set(U):
            s = [(b(Q[:i] + Q[i+1:]) if i % 2 == 0 else z3.Not(b(Q[:i] + Q[i+1:]))) for i in range(5)]; cons += [z3.Or(s), z3.Or([z3.Not(t) for t in s])]
    for six in itertools.combinations(P, 6):
        for pr in itertools.combinations(six, 2):
            if set(pr) & set(U):
                a, bb, c, d = [k for k in six if k not in pr]; B = lambda p, q: b(pr + (p, q))
                t1 = B(a, bb) == B(c, d); t2 = z3.Not(B(a, c) == B(bb, d)); t3 = B(a, d) == B(bb, c)      # "term = +1"
                cons.append(z3.Not(z3.And(t1 == t2, t2 == t3)))
    vals = []
    for e in edges:
        for u in ref2.edge_fans(V, U, e):
            N = U[:U.index(u)]; g, subs = ref2.slot_tuples(V, u, e); lg = b(g, N); S = [b(t, N) for t in subs]
            vals.append(z3.If(z3.And(lg, *[z3.Not(s) for s in S]), 1, z3.If(z3.And(z3.Not(lg), *S), -1, 0)))
    return var, cons, z3.Sum(vals), len(vals)
def zmax(S, total, ns, assume):
    S.push(); S.add(assume)
    if S.check() != z3.sat: S.pop(); return ref2.NEG
    w = S.model().eval(total, model_completion=True).as_long()
    while w < ns:
        S.push(); S.add(total >= w + 1); r = S.check()
        if r == z3.sat: w = S.model().eval(total, model_completion=True).as_long(); S.pop()
        else: S.pop(); break
    S.pop(); return w
F = set(ref2.fixedset(V, U)); res = []; tot = dict(entries=0, equal=0, neg=0)
jobs = [(cl, i) for cl in sample for i in sample[cl]]
for cl, i in jobs:
    c = json.load(open('%s/logs/prove4_%s.json' % (pk, cl)))['cases'][i] if False else None
certs = {cl: json.load(open('%s/logs/prove4_%s.json' % (pk, cl)))['cases'] for cl in sample}
for cl, i in jobs:
    c = certs[cl][i]; a = c['arc']; bits = [tuple(x) for x in c['bits']]; nb = len(bits); T = c['tables']; t0 = time.time()
    pts = ref2.arc_points(V, z, a); ed = ref2.arc_edges(V, z, a); j = pts[2]; bad = []; n_e = 0
    cube = lambda var: [var([Lb[x] for x in f]) == (s == 1) for f, s in c['cube']]
    st = lambda var, p, q: [var([Lb[x] for x in bt] + [p]) == bool((q >> k) & 1) for k, bt in enumerate(bits)]
    var, cons, total, ns = build(F | {j, j + 1}, [j]); S = z3.Solver(); S.add(cons); S.add(cube(var))
    qs = [(rng.randrange(1 << nb), rng.randrange(1 << nb)) for _ in range(per)] if nb else [(0, 0)]
    for q, r in set(qs):
        w = zmax(S, total, ns, st(var, j, q) + st(var, j + 1, r)); n_e += 1; tot['neg'] += (w == ref2.NEG)
        if w != T['W'][q][r]: bad.append(['W', q, r, w, T['W'][q][r]])
    for key, p, e in (('L', pts[0], ed[0]), ('R', pts[-1], ed[-1])):
        var, cons, total, ns = build(F | {p}, [e]); S = z3.Solver(); S.add(cons); S.add(cube(var))
        for q in set(rng.randrange(1 << nb) for _ in range(max(1, per // 4))):
            w = zmax(S, total, ns, st(var, p, q)); n_e += 1; tot['neg'] += (w == ref2.NEG)
            if w != T[key][q]: bad.append([key, q, w, T[key][q]])
    tot['entries'] += n_e; tot['equal'] += n_e - len(bad); res.append(dict(cls=cl, case=i, bits=nb, checked=n_e, bad=bad, sec=round(time.time() - t0, 1)))
    print(cl, i, nb, n_e, 'bad', len(bad), res[-1]['sec'], flush=True)
json.dump(dict(V=V, z=z, summary=tot, cases=res), open(out, 'w')); print(json.dumps(tot))
