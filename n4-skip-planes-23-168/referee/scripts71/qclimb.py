"""adversarial climb for Lemma Q: maximise |lk(H,K)| - (1/2 sum c_j + n/2 c_0) with spheres re-minimised each step."""
import sys, random, time, math
from fractions import Fraction as Fr
from qlib import *
import io, contextlib
_a = sys.argv; sys.argv = ['x', '0', 'mix', '0']
with contextlib.redirect_stdout(io.StringIO()):
    import t4_q as T
sys.argv = _a
seed, SECS = int(sys.argv[1]), float(sys.argv[2]); rng = random.Random(seed); T.rng = rng
def val(H, K):
    sph = T.sph_min(H, K, 1); n0 = T.s0_min(K, H, 120)
    lk = lk_fan(poly_edges(H), K)
    b = Fr(sum(crosscount(s, K) for s in sph), 2) + Fr(len(H)*crosscount(n0, K), 2)
    return abs(lk) - b, (lk, b), (sph, n0)
t0 = time.time(); best = None; log = open(f'qclimb_{seed}.log', 'w'); fails = 0; nchk = 0
while time.time() - t0 < SECS:
    n = rng.randint(5, 10); m = rng.randint(5, 12)
    H = T.torus(n, rng.randint(1, 3), rng.randint(1, 3), 1.0, 0.6); Kv = T.torus(m, rng.randint(1, 3), rng.randint(1, 4), 0.6, 1.0, phase=0.37)
    try: cur, inf, sp = val(H, poly_edges(Kv))
    except (Degenerate, TypeError): continue
    for st in range(300):
        if time.time() - t0 > SECS: break
        H2, K2 = list(H), list(Kv)
        L = H2 if rng.random() < 0.5 else K2; k = rng.randrange(len(L)); sc = rng.choice([1000, 10000, 100000])
        L[k] = tuple(t + rng.randint(-sc, sc) for t in L[k])
        try: v, inf2, sp2 = val(H2, poly_edges(K2))
        except (Degenerate, TypeError): continue
        if v >= cur or rng.random() < math.exp(float(v - cur)):
            H, Kv, cur, inf, sp = H2, K2, v, inf2, sp2
            if best is None or v > best:
                best = v; print(f'{time.time()-t0:.0f}s best={float(best)} lk,bound={inf} n={len(H)} m={len(Kv)}', file=log, flush=True)
                # full exact check (identity + simplicity) at the record
                try:
                    R = lemmaQ_check(H, sp[0], sp[1], poly_edges(Kv)); nchk += 1
                    if not (R['identity'] and R['simple'] and R['perj_ok'] and R['y0_ok']) or abs(R['lk']) > R['bound']: fails += 1; print('FAIL', R, file=log, flush=True)
                except (Degenerate, AssertionError, StopIteration): pass
print(f'FINAL best={float(best)} full checks={nchk} fails={fails}', file=log, flush=True)
