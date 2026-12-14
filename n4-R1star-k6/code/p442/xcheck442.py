"""xcheck442.py (P442): second, separately written encoding of the C_max SAT queries, with DRAT proofs.
GP clauses: P438's om438.Joint (truth-table clauses, reviewed in batch 24), one instance per lifting, the inf-sets of the copies tied
by equality clauses.  Crossing selectors, term literals and the cardinality (sequential counter, not a totalizer) are written here.
No implied crossing-count clauses.  Solvers: glucose4 (with DRAT proof), minisat22; optional drat-trim check.
usage: python3 xcheck442.py N KIND A OUTDIR [drat=PATH_TO_DRAT_TRIM] [dx=0] [solvers=glucose4,minisat22]
   KIND = QB (A ignored)  |  QL (lifting 0: X >= tau+1-A ; lifting 1: L >= A)"""
import sys, os, time, itertools, subprocess, json
PK = os.environ.get('P442_PK', '/home/claude/p442_pkg/p442-package')
sys.path.insert(0, os.path.join(PK, 'code/p438'))
import om438
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def Bn(n): return ((n - 1) * (n - 1)) // 4          # written independently of p439lib.B
def build(N, kind, a, dx):
    n = N - 1; k = 1 if kind == 'QB' else 2
    J = [om438.Joint(N, doms=[]) for _ in range(k)]; base = J[0].nv; off = [c * base for c in range(k)]
    cl = []
    for c in range(k):
        for q in J[c].gp: cl.append([(abs(l) + off[c]) * (1 if l > 0 else -1) for l in q])
    top = [k * base]
    def new(): top[0] += 1; return top[0]
    def var(c, S): return J[0].v[S] + off[c]
    for c in range(1, k):                                 # the copies share chi
        for t in itertools.combinations(range(N), 3):
            u = var(0, t + (N,)); w = var(c, t + (N,)); cl += [[-u, w], [u, -w]]
    chi = lambda t: var(0, tuple(t) + (N,))
    prs = [(i, j) for i in range(1, N) for j in range(i + 2, N)]
    cross = {}
    for (i, j) in prs:
        A, Bq, C, D = i - 1, i, j - 1, j
        t = [chi((Bq, C, D)), chi((A, C, D)), chi((A, Bq, D)), chi((A, Bq, C))]; s = new(); cross[(i, j)] = s
        # s <-> (t0 != t1) & (t1 != t2) & (t2 != t3): the alternating patterns + - + - and - + - + only
        for u, w in zip(t, t[1:]): cl += [[-s, u, w], [-s, -u, -w]]
        cl += [[s, -t[0], t[1], -t[2], t[3]], [s, t[0], -t[1], t[2], -t[3]]]
    def ge(c, P, kk):
        lits = []
        for (i, j) in P:
            s = cross[(i, j)]; x = var(c, (i - 1, i, j - 1, j)); p = new(); q = new()
            cl.extend([[-p, s], [-p, x], [p, -s, -x], [-q, -s, x], [q, s], [q, -x]]); lits += [p, q]
        need = kk + len(P)
        if need <= 0: return
        if need > len(lits): cl.append([]); return
        enc = CardEnc.atleast(lits=lits, bound=need, top_id=top[0], encoding=EncType.seqcounter)
        top[0] = max(top[0], enc.nv); cl.extend(enc.clauses)
    B = Bn(n) - dx; tau = Bn(n) + n - 2 - dx
    if kind == 'QB': ge(0, prs, B + 1)
    else: ge(0, prs, tau + 1 - a); ge(1, [p for p in prs if p[0] <= 2], a)
    cl.append([chi((0, 1, 2))])
    return top[0], cl

if __name__ == '__main__':
    N = int(sys.argv[1]); kind = sys.argv[2]; a = int(sys.argv[3]); outdir = sys.argv[4]; opt = dict(x.split('=') for x in sys.argv[5:])
    dx = int(opt.get('dx', 0)); os.makedirs(outdir, exist_ok=True); tag = '%s_N%d_a%d_dx%d' % (kind, N, a, dx)
    t0 = time.time(); nv, cl = build(N, kind, a, dx); res = {}
    cnf = os.path.join(outdir, tag + '.cnf'); drat = os.path.join(outdir, tag + '.drat')
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    for nm in opt.get('solvers', 'glucose4,minisat22').split(','):
        t1 = time.time()
        with Solver(name=nm, bootstrap_with=cl, with_proof=(nm == 'glucose4')) as s:
            r = s.solve(); res[nm] = (r, round(time.time() - t1, 1))
            if nm == 'glucose4' and r is False:
                pr = s.get_proof()
                with open(drat, 'w') as f: f.write('\n'.join(pr) + '\n')
                res['drat_lines'] = len(pr)
    verdict = None
    if 'drat' in opt and os.path.exists(drat) and res.get('glucose4', (None,))[0] is False:
        o = subprocess.run([opt['drat'], cnf, drat], capture_output=True, text=True).stdout
        verdict = 's VERIFIED' if 's VERIFIED' in o else ('s NOT VERIFIED' if 'NOT VERIFIED' in o else 'unknown')
    rec = dict(N=N, kind=kind, a=a, dx=dx, vars=nv, clauses=len(cl), res=res, drat_trim=verdict, sec=round(time.time() - t0, 1))
    print(json.dumps(rec), flush=True)
    with open(os.path.join(outdir, 'xcheck.jsonl'), 'a') as f: f.write(json.dumps(rec) + '\n')
