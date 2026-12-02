"""Referee hill climb on real maps for U={-2,0,1,3}: maximise S(U) (general maps and lifted/acyclic maps),
using the slot model for speed, verifying every record with deg by definition (ref.py).  At every record with
|S| >= 4b-6 the pieces and the window circuits are printed; Theorem G(b) is tested whenever |S| = 4b-5."""
import sys, random, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref import Map, det, sgn
from refG_real import pieces, window_lambdas

V = int(sys.argv[1]); kind = sys.argv[2]; steps = int(sys.argv[3]); seed = int(sys.argv[4]); sign = int(sys.argv[5]) if len(sys.argv) > 5 else 1
rng = random.Random(seed); b = (V - 3) // 2; m = lambda k: k % V; U = [0, 1, 3, m(-2)]
lifted = kind == 'lifted'
R = 60

def mk(P):
    if lifted:
        return [tuple(-v for v in (*p, 1)) if k in U else (*p, 1) for k, p in enumerate(P)]
    return P

def S_fast(C):
    try:
        M = Map(C)
    except ValueError:
        return None, None
    # A1 with ordering (0,1,3,-2)
    tot = 0; N = []
    for u in U:
        tot += M.negate(N).w_slots(u); N = N + [u]
    return tot, M

P = [tuple(rng.randint(-R, R) for _ in range(3 if lifted else 4)) for _ in range(V)]
while S_fast(mk(P))[0] is None:
    P = [tuple(rng.randint(-R, R) for _ in range(3 if lifted else 4)) for _ in range(V)]
best, M = S_fast(mk(P)); best *= sign
fails = 0; records = 0
for it in range(steps):
    Q = list(P); k = rng.randrange(V)
    if rng.random() < 0.7:
        Q[k] = tuple(c + rng.randint(-R // 3, R // 3) for c in Q[k])
    else:
        Q[k] = tuple(rng.randint(-R, R) for _ in range(len(Q[k])))
    v, M2 = S_fast(mk(Q))
    if v is None: continue
    v *= sign
    if v >= best:
        if v > best:
            records += 1
            Sdef = M2.S(U, rng)
            pc = pieces(M2, rng)
            ok = Sdef == sign * v and 4 * pc['S'] == pc['Qy'] + pc['Qx'] + 2 * pc['B3'] + 2 * pc['Bm'] and all(s == pc['S'] for s in pc['S4'])
            ok &= abs(pc['Qy']) <= 2 * V - 11 - pc['e3'] and abs(pc['Qx']) <= 2 * V - 11 - pc['em'] and abs(pc['B3']) <= V - 6 + pc['e3'] and abs(pc['Bm']) <= V - 6 + pc['em']
            ok &= abs(Sdef) <= 4 * b - 5
            if lifted: ok &= abs(Sdef) <= 4 * b - 6 and M2.deg(rng) == Sdef
            if abs(Sdef) >= 4 * b - 6:
                W1 = window_lambdas(M2, [0, 1, 2, 3, 4]); W2 = window_lambdas(M2, [-3, -2, -1, 0, 1])
                print(f'  record S={Sdef} pieces={pc} W1={W1} W2={W2}', flush=True)
                if abs(Sdef) == 4 * b - 5 and not (len(set(W1)) == 1 or len(set(W2)) == 1):
                    ok = False; print('THEOREM G(b) VIOLATED', mk(Q))
            if not ok:
                fails += 1; print('FAIL', mk(Q), pc, flush=True)
        P, best = Q, v
print(f'V={V} {kind} sign={sign:+d} seed={seed}: best sign*S = {best} (4b-6 = {4*b-6}, 4b-5 = {4*b-5}); records {records}, fails {fails}')
print('MAP', mk(P))
