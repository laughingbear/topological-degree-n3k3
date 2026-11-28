"""RUP proofs for UNSAT answers, checked with the referee's own checker (rup.py).
For every neighbourly 10-vertex sphere: the CNF 'GP + M_4(v)=9' (NO link bound) is refuted by Glucose 3 with proof
logging, and the DRUP proof is checked.  usage: rup_sweep.py neigh10 | special"""
import sys, json, time
sys.path.insert(0, '/home/claude/referee')
from lib import *
from sat import Enc, gp_clauses
import rup
from pysat.solvers import Solver
from multiprocessing import Pool


def prove(args):
    label, V, F, d, link = args
    e = Enc(V, norm(F))
    if e.degree_assumps(d, link) is None:      # d exceeds the number of facets not containing some vertex
        return {'label': label, 'd': d, 'link': link, 'answer': 'unsat', 'trivial': True, 'proof_ok': True, 'lemmas_checked': 0}
    cnf, nv = e.cnf(d, link=link)
    t = time.time()
    s = Solver(name='glucose3', bootstrap_with=cnf, with_proof=True)
    r = s.solve(); p = s.get_proof() if r is False else None; s.delete()
    if r is not False:
        return {'label': label, 'd': d, 'link': link, 'answer': 'sat' if r else 'unknown'}
    ok, n = rup.check(cnf, nv, p)
    return {'label': label, 'd': d, 'link': link, 'answer': 'unsat', 'proof_lines': len(p), 'lemmas_checked': n,
            'proof_ok': bool(ok), 'clauses': len(cnf), 'vars': nv, 'time': round(time.time() - t, 2)}


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'neigh10':
        jobs = [(i, 10, F, 9, False) for i, F in enumerate(load('data/neighbourly_10.json'))]
    elif mode in ('neigh10_tight', 'neigh10_tightsample', 'upto9_tight', 'a3_tight'):
        # first UNSAT degree (largest SAT degree of the referee's sweep + 1), no link bound
        job = mode.split('_')[0]
        R = [json.loads(l) for l in open('/home/claude/referee/out_sweep_%s_cadical153.jsonl' % job)]
        if job == 'neigh10':
            L = load('data/neighbourly_10.json'); get = lambda r: L[r['i']]
        elif job == 'upto9':
            S = load('data/spheres.json'); get = lambda r: S[r['i'].split(':')[0]][int(r['i'].split(':')[1])]
        else:
            S10 = load('data/spheres10.json.gz'); get = lambda r: S10[r['i']]
        jobs = []
        for r in R:
            m = max(int(d) for d, a in r['nolink'].items() if a == 'sat')
            if job == 'neigh10' and m == 8:
                continue        # d = 9 is covered by the mode 'neigh10'
            jobs.append((r['i'], r['V'], get(r), m + 1, False))
        if mode == 'neigh10_tightsample':      # full run would take hours with the python checker: random 150
            import random
            jobs = random.Random(7).sample(jobs, 150)
    else:
        N10 = load('data/neighbourly_10.json'); S = load('data/spheres.json'); R = load('data/record_spheres_V12_V14.json')
        jobs = []
        for i in (73, 74, 943):
            jobs += [('neigh10 #%d' % i, 10, N10[i], 9, True), ('neigh10 #%d' % i, 10, N10[i], 10, False)]
        for i in (0, 500, 1000, 2000, 3000, 3539):       # degree 8 / 7 on spheres where it is claimed impossible
            jobs += [('neigh10 #%d' % i, 10, N10[i], 8, True), ('neigh10 #%d' % i, 10, N10[i], 8, False)]
        jobs.append(('sphere_deg9 #101272', 10, load('data/sphere_deg9.json')['facets'], 10, False))
        jobs.append(('record V12', 12, R['V12_deg13_facets'], 14, False))
        jobs.append(('record V14', 14, R['V14_deg17_facets'], 18, False))
    out = []; t0 = time.time()
    with Pool(2) as p:
        for k, r in enumerate(p.imap(prove, jobs, chunksize=2)):
            out.append(r)
            if mode == 'special' or k % 25 == 0:
                print(k, r, '%.0fs' % (time.time() - t0), flush=True)
    bad = [r for r in out if r['answer'] != 'unsat' or not r['proof_ok']]
    print(mode, 'total', len(out), 'unsat with checked proof', sum(1 for r in out if r.get('proof_ok')), 'NOT proved:', bad[:10])
    json.dump(out, open('/home/claude/referee/out_rup_%s.json' % mode, 'w'))
