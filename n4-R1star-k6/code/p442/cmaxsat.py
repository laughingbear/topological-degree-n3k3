"""cmaxsat.py (P442 T2e): C_max(N) at the lifting level as SAT over ALL chirotopes (joint encoder, chi free).
Queries (UNSAT on all of them <=> C_max(N) holds at the lifting level; the right end follows by the mirror):
  QB      : some chirotope has a lifting with X >= B(n)+1
  QL a    : some chirotope has a lifting with L >= a and a lifting with X >= tau+1-a      (a = n-1 .. 2n-5)
Options:  nec=1 adds the necessary conditions of a violator that hold if C_max(N-2) holds (P442 T1): a third lifting with
          R >= n+1-kappa, split over the 16 corner patterns (kappa from the pattern), and for QB: kappa = 3 pattern, L >= n-1, R >= n-1.
          red=1 adds implied crossing-count clauses (number of crossing pairs >= the required sums).
usage: python3 cmaxsat.py N TIMEOUT_S OUT.jsonl [nec=0|1] [red=0|1] [solver=cadical153] [only=QB|QL] [amin=..] [amax=..] [dx=0]
 dx=1 is the positive control: X thresholds lowered by one (B(n) and tau replaced by B(n)-1, tau-1); tight cases must then be SAT."""
import sys, time, json, itertools, multiprocessing as mp
from p442lib import *

def build(N, kind, a, nec, red, pat, dx=0):
    n = N - 1; Bn = B(n) - dx; t = tau(n) - dx; P = pairs(N); L = bandL(N); R = bandR(N); C = corners(N)
    if kind == 'QB':
        J = Joint(N, 3 if nec else 1); J.ge(0, P, Bn + 1)
        if red: J.count_cross_ge(P, Bn + 1)
        if nec:
            J.ge(1, L, n - 1); J.ge(2, R, n - 1)
            if red: J.count_cross_ge(L, n - 1); J.count_cross_ge(R, n - 1)
    else:
        J = Joint(N, 3 if nec else 2); J.ge(0, P, t + 1 - a); J.ge(1, L, a)
        if red: J.count_cross_ge(P, t + 1 - a); J.count_cross_ge(L, a)
        if nec:
            c = sum(pat); kappa = c if c <= 3 else 2
            J.ge(2, R, n + 1 - kappa)
            if red: J.count_cross_ge(R, n + 1 - kappa)
    if pat is not None:
        for p, b in zip(C, pat): J.cl.append([J.cross(*p) if b else -J.cross(*p)])
    return J

def work(N, kind, a, nec, red, pat, solver, q, dx=0):
    t0 = time.time(); J = build(N, kind, a, nec, red, pat, dx)
    r, m = J.solve(solver); rec = dict(sat=bool(r), vars=J.nv, clauses=len(J.cl), sec=round(time.time() - t0, 1))
    if r:
        chi = J.chi_of(m); lifts = [J.lift_of(m, c) for c in range(J.k)]
        rec['mask'] = to_mask(chi, N); rec['gp_ok'] = all(check_model(N, chi, l) for l in lifts)
        rec['X0'] = val_sum(N, chi, lifts[0], pairs(N)); rec['L1'] = val_sum(N, chi, lifts[1], bandL(N)) if J.k > 1 else None
    q.put(rec)

if __name__ == '__main__':
    N = int(sys.argv[1]); TO = float(sys.argv[2]); out = sys.argv[3]; opt = dict(x.split('=') for x in sys.argv[4:])
    nec = int(opt.get('nec', 0)); red = int(opt.get('red', 1)); solver = opt.get('solver', 'cadical153'); only = opt.get('only'); dx = int(opt.get('dx', 0))
    n = N - 1; jobs = []
    if only in (None, 'QB'):
        jobs.append(('QB', None, (1, 1, 1, 0) if nec else None))
        if nec: jobs += [('QB', None, p) for p in ((1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1))]
    if only in (None, 'QL'):
        for a in range(int(opt.get('amin', n - 1)), int(opt.get('amax', 2 * n - 5)) + 1):
            if nec: jobs += [('QL', a, p) for p in itertools.product((0, 1), repeat=4)]
            else: jobs.append(('QL', a, None))
    print('# cmaxsat N', N, 'B', B(n), 'tau', tau(n), 'nec', nec, 'red', red, solver, 'jobs', len(jobs), 'timeout', TO, 'dx (thresholds on X lowered by)', dx, flush=True)
    T0 = time.time(); nsat = nun = nto = 0
    for kind, a, pat in jobs:
        q = mp.Queue(); p = mp.Process(target=work, args=(N, kind, a, nec, red, pat, solver, q, dx)); p.start(); t0 = time.time(); rec = None
        while time.time() - t0 < TO:
            try: rec = q.get(timeout=1); break
            except Exception:
                if not p.is_alive(): break
        if rec is None: p.terminate(); rec = dict(sat=None, timeout=True, sec=round(time.time() - t0, 1)); nto += 1
        else: nsat += rec['sat']; nun += not rec['sat']
        p.join(5); rec.update(N=N, kind=kind, a=a, pat=pat, nec=nec, red=red, solver=solver, dx=dx); jlog(out, rec)
        print(kind, 'a', a, 'pat', pat, '->', {True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[rec['sat']], rec.get('sec'), 's', rec.get('mask', ''), rec.get('X0', ''), rec.get('L1', ''), flush=True)
    print('# done N', N, 'UNSAT', nun, 'SAT', nsat, 'TIMEOUT', nto, 'sec', round(time.time() - T0))
