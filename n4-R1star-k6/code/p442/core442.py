"""core442.py (P442 PH3, core-case split): for each corner pattern p (which of (1,n-1),(1,n),(2,n-1),(2,n) cross) and thresholds
l_L >= a (a >= n-1, i.e. x_L >= 1), l_R >= b with b >= n+1-kappa (the least b for which the cell can be in the P433 core case):
max Phi by SAT (three liftings, chi free, pattern as units), the model's EXACT (Phi, l_L, l_R, c), whether that exact chirotope is in
the core case, the two step bounds and the C_max bound.
usage: python3 core442.py N OUT.jsonl [timeout=600]"""
import sys, time, json, itertools, multiprocessing as mp
from p442lib import *

def work(N, v, a, b, pat, q):
    J = Joint(N, 3); P = pairs(N); L = bandL(N); R = bandR(N)
    for p, bit in zip(corners(N), pat): J.cl.append([J.cross(*p) if bit else -J.cross(*p)])
    if v is not None: J.ge(0, P, v); J.count_cross_ge(P, v)
    J.ge(1, L, a); J.ge(2, R, b); J.count_cross_ge(L, a); J.count_cross_ge(R, b)
    r, m = J.solve('cadical153'); rec = dict(sat=bool(r))
    if r:
        chi = J.chi_of(m); lifts = [J.lift_of(m, c) for c in range(3)]
        assert all(check_model(N, chi, l) for l in lifts)
        rec['mask'] = to_mask(chi, N); rec['q'] = quantities(N, chi)
    q.put(rec)
def ask(N, v, a, b, pat, TO):
    q = mp.Queue(); p = mp.Process(target=work, args=(N, v, a, b, pat, q)); p.start(); t0 = time.time(); rec = None
    while time.time() - t0 < TO:
        try: rec = q.get(timeout=1); break
        except Exception:
            if not p.is_alive(): break
    if rec is None: p.terminate(); rec = dict(sat=None)
    p.join(5); rec['sec'] = round(time.time() - t0, 1); return rec
def step_bounds(n, xL, xR, k):
    Bn = B(n); return Bn + xR - max(0, xL + 2 - k), Bn + xL - max(0, xR + 2 - k)

if __name__ == '__main__':
    N = int(sys.argv[1]); out = sys.argv[2]; opt = dict(x.split('=') for x in sys.argv[3:]); TO = float(opt.get('timeout', 600))
    n = N - 1; Bn = B(n); t = tau(n); T0 = time.time()
    print('# core split N', N, 'B', Bn, 'tau', t, flush=True)
    for pat in itertools.product((0, 1), repeat=4):
        c = sum(pat); k = c if c <= 3 else 2
        for a in range(n - 1, 2 * n - 4):
            dead_a = False
            for b in range(n + 1 - k, 2 * n - 4):
                r0 = ask(N, None, a, b, pat, TO)
                if r0['sat'] is not True:
                    if b == n + 1 - k: dead_a = True
                    break
                v = min(Bn, t - max(a, b)); g = None
                while v >= 0:
                    r = ask(N, v, a, b, pat, TO)
                    if r['sat'] is True: g = v; break
                    if r['sat'] is None: break
                    v -= 1
                if g is None: print('pat', pat, 'a', a, 'b', b, 'TIMEOUT'); continue
                q = r['q']; xL = q['lL'] - (n - 2); xR = q['lR'] - (n - 2); kk = q['kappa']
                sR, sL = step_bounds(n, xL, xR, kk); need = Bn - max(xL, xR, 0)
                core = (xL > 0 and 2 - kk < xR < 2 * xL + kk - 2) or (xR > 0 and 2 - kk < xL < 2 * xR + kk - 2)
                rec = dict(N=N, pat=pat, c=c, a=a, b=b, g=g, mask=r['mask'], U=q['U'], phi=q['phi'], lL=q['lL'], lR=q['lR'], xL=xL, xR=xR, kappa=kk,
                           step=min(sR, sL), cmax_bound=need, deficit=min(sR, sL) - need, margin=q['phi'] - need, core=core)
                jlog(out, rec)
                print('pat', pat, 'thr x', (a - n + 2, b - n + 2), 'max Phi', g, '| model exact x', (xL, xR), 'kappa', kk, 'Phi', q['phi'], 'core', core,
                      'step bound', min(sR, sL), 'C_max bound', need, 'step deficit', min(sR, sL) - need, 'C_max margin', q['phi'] - need, flush=True)
            if dead_a: break
    print('# done sec', round(time.time() - T0))
