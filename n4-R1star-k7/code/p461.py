
# P461 (Opus, 2026-12-14): QB0 at N = 16 as DIMACS + streamed cube solves.
# build:  python p461.py build N K tag [sym] [card]   -> cnf/<tag>.cnf + cnf/<tag>.json
# cube:   python p461.py cube tag mask                 -> one JSON line to logs/<tag>.cubes.jsonl  (mask -1 = no cube)
import sys, os, time, json, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from itertools import combinations
CUBE_T = [(0,1,3),(0,1,4),(0,2,3),(0,2,4),(1,2,3),(1,2,4)]

def lex_leq(e, a, b):
    """clauses for vector a <=lex b (lists of literals, true = 1)."""
    eq_prev = None
    for i, (x, y) in enumerate(zip(a, b)):
        # if all previous equal then x <= y : clause (-eq_prev v -x v y)
        pre = [] if eq_prev is None else [-eq_prev]
        e.cl.append(pre + [-x, y])
        if i == len(a) - 1: break
        q = e.new()  # q -> eq_prev & (x == y)
        if eq_prev is not None: e.cl.append([-q, eq_prev])
        e.cl += [[-q, -x, y], [-q, x, -y]]
        # q <- eq_prev & x==y  (needed so the chain is forced)
        base = [] if eq_prev is None else [-eq_prev]
        e.cl += [base + [q, x, y], base + [q, -x, -y]]
        eq_prev = q

def build(N, K, tag, sym=False, card=False):
    from p457 import build as b457
    from pysat.card import CardEnc, EncType
    n = N - 1; t0 = time.time(); e = b457(N, 'QB0', K)
    full = list(range(n + 1)); INF = N
    chiv = lambda t: e.xv[0][tuple(sorted(t)) + (INF,)]
    if card:
        cs = [e.cross_lit(full[i-1], full[i], full[j-1], full[j]) for i in range(1, n + 1) for j in range(i + 2, n + 1)]
        cnf = CardEnc.atleast(lits=cs, bound=K, top_id=e.nv, encoding=EncType.totalizer)
        e.nv = max(e.nv, cnf.nv); e.cl += cnf.clauses
    if sym:
        # rho = reversal i -> n-i, then INF reoriented so chi(012)=+ :  chi_rho(t) = chi(sigma t) * chi(n-2,n-1,n)
        # f_i = [chi(t_i) = -] for the cube triples, g_i = [chi_rho(t_i) = -]; impose f <=lex g  (rho is an involution
        # preserving every constraint, so some member of each orbit survives).
        s = lambda t: tuple(sorted(n - x for x in t))
        cn = chiv((n - 2, n - 1, n))
        f = [-chiv(t) for t in CUBE_T]
        g = []
        for t in CUBE_T:
            a = chiv(s(t)); z = e.new()   # z <-> (chi(sigma t)*cn = -) <-> a xor cn
            e.cl += [[-z, a, cn], [-z, -a, -cn], [z, -a, cn], [z, a, -cn]]
            g.append(z)
        lex_leq(e, f, g)
    tb = time.time() - t0
    os.makedirs(f'{HERE}/cnf', exist_ok=True)
    with open(f'{HERE}/cnf/{tag}.cnf', 'w') as fh:
        fh.write(f'p cnf {e.nv} {len(e.cl)}\n')
        for c in e.cl: fh.write(' '.join(map(str, c)) + ' 0\n')
    meta = dict(N=N, K=K, sym=sym, card=card, nv=e.nv, ncl=len(e.cl), build_s=round(tb, 1),
                xv=[[list(S), v] for S, v in e.xv[0].items()],
                cubevars=[chiv(t) for t in CUBE_T],
                maxrss_mb=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024))
    json.dump(meta, open(f'{HERE}/cnf/{tag}.json', 'w'))
    print(json.dumps({k: v for k, v in meta.items() if k not in ('xv',)}), flush=True)

def check_model(meta, mdl):
    from p453lib import is_chirotope, lifting_ok, Xpath, Bn
    N = meta['N']; n = N - 1; ms = set(x for x in mdl if x > 0)
    Y = {tuple(S): (1 if v in ms else -1) for S, v in meta['xv']}
    chi = {S[:3]: v for S, v in Y.items() if S[3] == N}; X = {S: v for S, v in Y.items() if S[3] != N}
    assert is_chirotope(chi, tuple(range(N)), 3) and lifting_ok(chi, X, N)
    full = list(range(n + 1)); xp = Xpath(chi, X, full)
    subs = [Xpath(chi, X, [v for v in full if v not in (l, l + 1)]) for l in range(n)]
    assert xp >= meta['K'] and max(subs) <= Bn(n - 2), (xp, subs)
    return dict(X=xp, maxsub=max(subs), chi={'%d,%d,%d' % t: v for t, v in chi.items()},
                Xl={'%d,%d,%d,%d' % S: v for S, v in X.items()})

def cube(tag, mask):
    from pysat.solvers import Solver
    meta = json.load(open(f'{HERE}/cnf/{tag}.json'))
    assum = [(-v if (mask >> i) & 1 else v) for i, v in enumerate(meta['cubevars'])] if mask >= 0 else []
    t0 = time.time(); s = Solver(name='cadical153')
    with open(f'{HERE}/cnf/{tag}.cnf') as fh:
        fh.readline()
        for line in fh:
            s.add_clause([int(x) for x in line.split()[:-1]])
    for a in assum: s.add_clause([a])
    tl = time.time() - t0; t0 = time.time()
    ok = s.solve(); ts = time.time() - t0
    rec = dict(tag=tag, mask=mask, sat=ok, load_s=round(tl, 1), solve_s=round(ts, 1),
               maxrss_mb=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024),
               end=time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime()))
    if ok:
        mdl = s.get_model(); info = check_model(meta, mdl)
        rec.update(X=info['X'], maxsub=info['maxsub'], recheck='GP+lifting+X+subpaths OK')
        json.dump(info, open(f'{HERE}/logs/{tag}_model_{mask}.json', 'w'))
    s.delete()
    line = json.dumps(rec); print(line, flush=True)
    with open(f'{HERE}/logs/{tag}.cubes.jsonl', 'a') as fh: fh.write(line + '\n')

if __name__ == '__main__':
    os.makedirs(f'{HERE}/logs', exist_ok=True)
    if sys.argv[1] == 'build':
        build(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], 'sym' in sys.argv[5:], 'card' in sys.argv[5:])
    else:
        cube(sys.argv[2], int(sys.argv[3]))
