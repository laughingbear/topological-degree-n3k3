"""profile442.py (P442 PH3): exact profile g_N(a,b) = max Phi over all chirotopes with l_L >= a and l_R >= b (lifting level),
by SAT with three liftings sharing chi (lifting 0: X >= v, 1: L >= a, 2: R >= b).  By the mirror g(a,b) = g(b,a): only a >= b is run.
For each cell: feasibility of (a,b) alone, then v descends from min(B, tau - a) (C_max, checked separately by cmaxsat) to the first SAT.
The model of the maximum is checked directly (GP of each lifting, sums recomputed) and its exact fixed-chi quantities are logged.
usage: python3 profile442.py N OUT.jsonl [amin=n-3] [bmin=n-3] [timeout=600]"""
import sys, time, json, multiprocessing as mp
from p442lib import *

def work(N, v, a, b, q):
    J = Joint(N, 3); P = pairs(N); L = bandL(N); R = bandR(N)
    if v is not None: J.ge(0, P, v); J.count_cross_ge(P, v)
    J.ge(1, L, a); J.ge(2, R, b); J.count_cross_ge(L, a); J.count_cross_ge(R, b)
    r, m = J.solve('cadical153'); rec = dict(sat=bool(r))
    if r:
        chi = J.chi_of(m); lifts = [J.lift_of(m, c) for c in range(3)]
        assert all(check_model(N, chi, l) for l in lifts)
        assert val_sum(N, chi, lifts[1], L) >= a and val_sum(N, chi, lifts[2], R) >= b and (v is None or val_sum(N, chi, lifts[0], P) >= v)
        rec['mask'] = to_mask(chi, N); rec['q'] = quantities(N, chi)
    q.put(rec)
def ask(N, v, a, b, TO):
    q = mp.Queue(); p = mp.Process(target=work, args=(N, v, a, b, q)); p.start(); t0 = time.time(); rec = None
    while time.time() - t0 < TO:
        try: rec = q.get(timeout=1); break
        except Exception:
            if not p.is_alive(): break
    if rec is None: p.terminate(); rec = dict(sat=None)
    p.join(5); rec['sec'] = round(time.time() - t0, 1); return rec

if __name__ == '__main__':
    N = int(sys.argv[1]); out = sys.argv[2]; opt = dict(x.split('=') for x in sys.argv[3:]); n = N - 1
    amin = int(opt.get('amin', n - 3)); bmin = int(opt.get('bmin', n - 3)); TO = float(opt.get('timeout', 600)); Bn = B(n); t = tau(n)
    print('# profile N', N, 'B', Bn, 'tau', t, 'n-2', n - 2, flush=True); T0 = time.time()
    for a in range(amin, 2 * n - 4):
        dead = False
        for b in range(bmin, a + 1):
            if dead: break
            r0 = ask(N, None, a, b, TO)
            if r0['sat'] is not True:
                print('a', a, 'b', b, 'x', (a - n + 2, b - n + 2), 'bands alone:', {False: 'INFEASIBLE', None: 'TIMEOUT'}[r0['sat']], r0['sec'], flush=True)
                jlog(out, dict(N=N, a=a, b=b, g=None, feasible=r0['sat'])); dead = True; continue
            v = min(Bn, t - a); g = None; steps = []
            while v >= 0:
                r = ask(N, v, a, b, TO); steps.append((v, r['sat'], r['sec']))
                if r['sat'] is True: g = v; break
                if r['sat'] is None: break
                v -= 1
            qv = r.get('q') if g is not None else None
            rec = dict(N=N, a=a, b=b, xL=a - n + 2, xR=b - n + 2, g=g, cmax_margin=(None if g is None else g + a - t), steps=steps, mask=r.get('mask'), q=qv)
            jlog(out, rec)
            print('a', a, 'b', b, 'x', (a - n + 2, b - n + 2), 'g =', g, 'C_max margin', rec['cmax_margin'], 'steps', steps,
                  'model (U,Phi,lL,lR,c):', None if qv is None else (qv['U'], qv['phi'], qv['lL'], qv['lR'], qv['c']), flush=True)
        if a > amin and dead and b == bmin: break
    print('# done sec', round(time.time() - T0))
