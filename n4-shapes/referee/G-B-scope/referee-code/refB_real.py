"""Referee: Theorem B on real maps with own exact code.  Random maps and hill climbs (max |S|) for several shapes;
checks Step 0 identity (4S = sum Q_j + 2 sum B_z, and S by each of the four orderings = deg C - deg C^(U)),
L1, L1', L2, L3 with their e/d terms, the coupling loss >= 2 per z, and |S| <= floor(h(V-2-h)/2) (when E <= 3)."""
import sys, os, random, math, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref import Map, random_map, random_lifted

def analyse(M, K, Z, rng):
    V = M.V; n = V - 4; l = len(K); k = len(Z); U = K + Z
    cache = {}
    def w(u, N):
        key = (u % V, frozenset(x % V for x in N))
        if key not in cache: cache[key] = M.negate(N).w(u % V, rng)
        return cache[key]
    Q = {}
    for j, y in enumerate(K):
        L = K[:j]; R = K[j + 1:]
        Q[j + 1] = w(y, L) + w(y, R) + w(y, L + Z) + w(y, R + Z)
    B = {}
    for i, z in enumerate(Z):
        after = Z[i + 1:]; B[z] = w(z, after) + w(z, [u for u in U if u != z and u not in after])
    S = M.S(U, rng)
    orders = [K + Z, K[::-1] + Z, Z[::-1] + K[::-1], Z[::-1] + K]
    S4 = [sum(w(u, o[:i]) for i, u in enumerate(o)) for o in orders]
    rep = dict(S=S, S4=S4, Q=Q, B=B)
    ok = all(s == S for s in S4) and 4 * S == sum(Q.values()) + 2 * sum(B.values())
    sg = M.sign
    c = math.ceil((l - 2) / 2); base = 2 * c + 2 * (n - l + 2 - 2 * k) + 2 * k
    e1 = sum(sg(K[0], K[1], z - 1, z) == sg(K[0], K[1], z, z + 1) for z in Z)
    el = sum(sg(K[-2], K[-1], z - 1, z) == sg(K[-2], K[-1], z, z + 1) for z in Z)
    ok &= abs(Q[1]) <= base - e1 and abs(Q[l]) <= base - el
    for j in range(2, l):
        inner = max(0, l - j - 2) + max(0, j - 3)
        ok &= abs(Q[j]) <= ((n + 1 - k - inner) if k else 2 * math.ceil((n - inner) / 2))
    for z in Z:
        d = sum(sg(K[i], K[i + 1], z - 1, z) != sg(K[i], K[i + 1], z, z + 1) for i in range(l - 1))
        ok &= abs(B[z]) <= V - 3 - k - d
    # coupling: loss at z >= 2 relative to no-e no-d bounds (signed version, in the direction of S)
    s_ = 1 if S >= 0 else -1
    loss = 0
    for z in Z:
        Ez = [i for i in range(l - 1) if sg(K[i], K[i + 1], z - 1, z) == sg(K[i], K[i + 1], z, z + 1)]
        lz = int(0 in Ez) + int(l - 2 in Ez) + 2 * (l - 1 - len(Ez))
        ok &= lz >= 2
    rep['ok'] = ok
    return rep

def S_fast(M, U):
    tot = 0; N = []
    for u in U:
        tot += M.negate(N).w_slots(u); N = N + [u]
    return tot

def climb(V, K, Z, steps, seed, lifted, sign):
    rng = random.Random(seed); U = K + Z; h = len(U); R = 60
    def mk(P):
        if lifted: return [tuple(-v for v in (*p, 1)) if k_ in U else (*p, 1) for k_, p in enumerate(P)]
        return P
    def val(P):
        try: M = Map(mk(P))
        except ValueError: return None, None
        return sign * S_fast(M, U), M
    while True:
        P = [tuple(rng.randint(-R, R) for _ in range(3 if lifted else 4)) for _ in range(V)]
        best, M = val(P)
        if best is not None: break
    fails = 0; recs = 0; last = None
    for it in range(steps):
        Q = list(P); kk = rng.randrange(V)
        Q[kk] = tuple(c + rng.randint(-R // 3, R // 3) for c in Q[kk]) if rng.random() < 0.7 else tuple(rng.randint(-R, R) for _ in range(len(Q[kk])))
        v, M2 = val(Q)
        if v is None: continue
        if v >= best:
            if v > best:
                rep = analyse(M2, K, Z, rng); recs += 1
                if rep['S'] != sign * v: rep['ok'] = False
                if lifted and (abs(M2.deg(rng)) > h * (V - 2 - h) // 2 or M2.deg(rng) != rep['S']): rep['ok'] = False
                if not rep['ok']: fails += 1; print('FAIL', mk(Q), rep)
                last = rep
            P, best = Q, v
    return best, recs, fails, last

if __name__ == '__main__':
    nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    shapes = [(9, [0, 1, 2], []), (9, [0, 1, 2], [6]), (9, [0, 1, 2, 3], []), (11, [0, 1, 2], [7]), (11, [0, 1, 2, 3], [7]), (11, [0, 1, 2], [5, 8]),
              (11, [0, 1, 2, 3, 4], []), (13, [0, 1, 2, 3], [8]), (13, [0, 1, 2], [5, 10])]
    rng = random.Random(7)
    for V, K, Z in shapes:
        h = len(K) + len(Z); tgt = h * (V - 2 - h) // 2
        fails = 0; mx = 0
        for t in range(nrand):
            M = random_lifted(V, rng, U=K + Z) if t % 2 else random_map(V, rng)
            rep = analyse(M, K, Z, rng); fails += not rep['ok']; mx = max(mx, abs(rep['S']))
            if t % 2 and abs(M.deg(rng)) > tgt: fails += 1; print('LAW FAIL', M.C)
        print(f'V={V} K={K} Z={Z}: random {nrand} maps, failures {fails}, max|S| {mx} (target {tgt})', flush=True)
        for lifted in (False, True):
            for sign in (1, -1):
                best, recs, f, last = climb(V, K, Z, steps, 11 + sign, lifted, sign)
                print(f'   climb {"lifted" if lifted else "general"} sign={sign:+d}: best sign*S = {best} (target {tgt}); records {recs}, fails {f}; last Q={last["Q"] if last else None} B={last["B"] if last else None}', flush=True)
