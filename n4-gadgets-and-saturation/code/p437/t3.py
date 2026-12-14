
"""t3.py -- P437 PH1/PH2 (post-hoc): oriented-matroid liftings.
usage: python3 t3.py validate | ph1 <out.jsonl> | ph2 <out.jsonl>
Lifting = uniform rank-4 chirotope on {0..N-1, inf=N} (all 3-term Grassmann-Pluecker relations) with chi~(a,b,c,inf) = chi(a,b,c).
Variable v_S (S a 4-subset of 0..N-1) = sign of det of the lifted rows (g_l, h_l), l in S sorted.  s_S = iota*eta = v_S on crossing sets."""
import sys, json, os, itertools, time, random, ast
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rlib22 as R
from pysat.solvers import Solver
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2
HERE = os.path.dirname(os.path.abspath(__file__))

def perm_sign(t):
    s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
    return s

def encode(N, ch):
    var = {S: k + 1 for k, S in enumerate(itertools.combinations(range(N), 4))}
    def lit(t):                      # ordered 4-tuple -> (constant sign or None, var or None, perm sign)
        st = tuple(sorted(t)); ps = perm_sign(t)
        if st[3] == N: return (ps * ch[st[:3]], None)
        return (ps, var[st])
    clauses = set()
    E = list(range(N + 1))
    for x, y in itertools.combinations(E, 2):
        rest = [e for e in E if e != x and e != y]
        for a, b, c, d in itertools.combinations(rest, 4):
            terms = [(1, lit((x, y, a, b)), lit((x, y, c, d))), (-1, lit((x, y, a, c)), lit((x, y, b, d))), (1, lit((x, y, a, d)), lit((x, y, b, c)))]
            vs = sorted({l[1] for _, l1, l2 in terms for l in (l1, l2) if l[1] is not None})
            for bits in itertools.product((1, -1), repeat=len(vs)):
                asg = dict(zip(vs, bits)); vals = []
                for e, l1, l2 in terms:
                    p = e
                    for l in (l1, l2): p *= l[0] * (asg[l[1]] if l[1] is not None else 1)
                    vals.append(p)
                if vals[0] == vals[1] == vals[2]:
                    clauses.add(tuple(-v if asg[v] > 0 else v for v in vs))
    return var, [list(c) for c in clauses]

def det4(M):
    tot = 0
    for r in range(4):
        rows = [M[x][:3] for x in range(4) if x != r]
        tot += (-1) ** (r + 3) * M[r][3] * R.det3i(*rows)
    return tot

def load():
    import json
    out = []
    d = json.load(open(HERE + '/data/p433_saturated.json'))
    for N in (6, 8, 10, 12):
        for h in d[str(N)]: out.append(('sat', N, int(h, 16)))
    for line in open(HERE + '/data/p435_vectors.jsonl'):
        r = json.loads(line); out.append(('p435', len(r['int_vectors']), int(r['mask'], 16)))
    d = json.loads(open(HERE + '/data/freecmax22_N9.log').read().strip().splitlines()[0])
    for e in d['free_list']: out.append(('Cmax9', 9, int(e['m'], 16)))
    return out

def sat_free(N, ch, C, var, cl, solvers=('cadical153', 'glucose4', 'minisat22')):
    units = [[var[S]] for S in C.pairs.values()]; res = {}
    for nm in solvers:
        with Solver(name=nm, bootstrap_with=cl + units) as s: res[nm] = s.solve()
    return res

def phi_om(N, ch):
    C = R.Chiro(N, ch, cells=False); var, cl = encode(N, ch)
    w = WCNF()
    for c in cl: w.append(c)
    for S in C.pairs.values(): w.append([var[S]], weight=1)
    with RC2(w) as rc:
        m = rc.compute(); cost = rc.cost
    return C.U - 2 * cost, C.U

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'validate':
        # (1) real lifts must satisfy every clause: random integer heights on the p435 / addendum realisations; (2) the exact truly-free
        # heights of t2.log must satisfy the clauses AND the crossing units.
        random.seed(437); tot = 0
        recs = [json.loads(l) for l in open(HERE + '/logs/t2.log')]
        vecs = {int(json.loads(l)['mask'], 16): json.loads(l)['int_vectors'] for l in open(HERE + '/data/p435_vectors.jsonl')}
        for r in recs:
            mask = int(r['mask'], 16)
            if mask not in vecs: continue
            G = vecs[mask]; N = len(G); ch, z = R.vectors_to_chi(G); var, cl = encode(N, ch); C = R.Chiro(N, ch, cells=False)
            hs = [[random.randint(-10 ** 6, 10 ** 6) for _ in range(N)] for _ in range(5)]
            if 'h' in r: hs.append(r['h'])
            for k, h in enumerate(hs):
                val = {}
                for S, v in var.items():
                    dd = det4([list(G[x]) + [h[x]] for x in S]); assert dd != 0
                    val[v] = dd > 0
                bad = sum(1 for c in cl if not any((val[abs(l)] if l > 0 else not val[abs(l)]) for l in c))
                unit_ok = all(val[var[S]] for S in C.pairs.values()) if (k == 5) else None
                tot += 1
                print('validate N', N, r['mask'][:12], 'heights', ('t2 exact' if k == 5 else 'random'), 'clauses', len(cl), 'violated', bad, 'all crossing +', unit_ok, flush=True)
                assert bad == 0 and unit_ok in (None, True)
        print('validate OK', tot, 'lifts')
    elif mode == 'ph1':
        with open(sys.argv[2], 'w') as f:
            for tag, N, mask in load():
                t0 = time.time(); ch = R.mask_to_chi(N, mask); C = R.Chiro(N, ch, cells=False); var, cl = encode(N, ch)
                res = sat_free(N, ch, C, var, cl)
                rec = {'tag': tag, 'N': N, 'mask': hex(mask), 'U': C.U, 'clauses': len(cl), 'sat': res, 'sec': round(time.time() - t0, 1)}
                f.write(json.dumps(rec) + '\n'); f.flush(); print(tag, N, hex(mask)[:12], 'U', C.U, res, rec['sec'], flush=True)
    elif mode == 'ph2':
        with open(sys.argv[2], 'w') as f:
            for tag, N, mask in load():
                if tag != 'Cmax9': continue
                ch = R.mask_to_chi(N, mask); p, U = phi_om(N, ch); rows = []
                for m in range(N):
                    cm = R.restrict_chi(ch, [x for x in range(N) if x != m]); pm, Um = phi_om(N - 1, cm); rows.append((m, Um, pm))
                rec = {'tag': tag, 'N': N, 'mask': hex(mask), 'U': U, 'PhiOM': p, 'minors': rows}
                f.write(json.dumps(rec) + '\n'); f.flush(); print(hex(mask)[:14], 'U', U, 'PhiOM', p, 'minor PhiOM', [r_[2] for r_ in rows], flush=True)
    print('done')
