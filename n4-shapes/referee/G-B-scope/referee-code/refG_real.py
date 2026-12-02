"""Referee check of Theorem G on real maps with the referee's own exact code (ref.py).
 1. Lemma M and w_y(slots) == w_y(definition) on random maps.
 2. the V=9 witness data/sharp_V9.json: half-space set? deg C = -6?  deg via two independent u.
 3. Step 0 identity, piece bounds (Steps 1-3), and the per-slot contribution formulas of Steps 1-2,
    on random general and lifted maps, V = 9, 11, 13; equality cases recorded.
 4. Theorem G(b) on general maps: whenever S = 4b-5 (if ever) a window is totally cyclic.
 5. Corollary: on lifted maps with U negated (U half-space), |deg| <= 4b-6.
"""
import sys, json, random, itertools, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref import Map, random_map, random_lifted, check_lemma_M, halfspace_sets, det, sgn

def pieces(M, rng):
    V = M.V; m = lambda k: k % V
    y, x, z1, z2 = 0, 1, 3, m(-2); Z = [z1, z2]; U = [y, x, z1, z2]
    cache = {}
    def w(u, N):
        key = (u, frozenset(m(k) for k in N))
        if key not in cache:
            cache[key] = M.negate(N).w(u, rng)
        return cache[key]
    Qy = sum(w(y, N) for N in ([], [x], Z, [x] + Z))
    Qx = sum(w(x, N) for N in ([], [y], Z, [y] + Z))
    B3 = w(z1, [z2]) + w(z1, [y, x])
    Bm = w(z2, []) + w(z2, [y, x, z1])
    S = M.S(U, rng)
    # 4 orderings directly (A1)
    def A1(order):
        tot = 0
        for i, u in enumerate(order):
            tot += w(u, order[:i])
        return tot
    S4 = [A1(o) for o in ([y, x, z1, z2], [x, y, z1, z2], [z2, z1, x, y], [z2, z1, y, x])]
    s = M.sign
    e3 = int(s(0, 1, 2, 3) == s(0, 1, 3, 4)); em = int(s(0, 1, -3, -2) == s(0, 1, -2, -1))
    return dict(S=S, S4=S4, Qy=Qy, Qx=Qx, B3=B3, Bm=Bm, e3=e3, em=em)

def slot_contrib_check(M):
    """Steps 1-2 slot by slot: the total contribution of each slot of the fan of y (resp. x) over the four maps
    equals the formula in CLAIMS (free slots: 2 p_j [sigma_j = tau_{j+1} = -tau_j]; Z-slots: the stated conditions)."""
    V = M.V; m = lambda k: k % V; s = M.sign
    y, x, z1, z2 = 0, 1, 3, m(-2); Z = [z1, z2]
    bad = []
    # fan of y
    sig = {j: s(0, 1, j, j + 1) for j in range(2, V - 1)}
    p = {j: s(-1, 0, j, j + 1) for j in range(2, V - 2)}
    tau = {k: s(-1, 0, k, 1) for k in range(2, V - 1)}
    maps = {(a, c): M.negate(([x] if a else []) + (Z if c else [])) for a in (0, 1) for c in (0, 1)}
    def tot(y_, j):
        t = 0
        for (a, c), Mm in maps.items():
            pp, qq, tt = Mm.fan_signs(y_)
            if pp[j] == qq[j] == tt[m(j + 1)] == -tt[j]:
                t += pp[j]
        return t
    for j in range(4, V - 3):  # free slots 4..V-4
        f = 2 * p[j] * int(sig[j] == tau[j + 1] == -tau[j])
        if tot(y, j) != f: bad.append(('y free', j, tot(y, j), f))
    # slot (2,3): covers for one (a,c) iff sigma2 = tau3 ; contribution p2*Gamma with Gamma = -tau2*sigma2
    t23 = tot(y, 2); f23 = (p[2] * (-tau[2] * sig[2])) if sig[2] == tau[3] else 0
    if t23 != f23: bad.append(('y (2,3)', t23, f23))
    t34 = tot(y, 3)
    # (3,4): p3 G = s3 A G = tau4 A = -tau3 A G ; needs s3 = -tau3, A = p3 s3, G = tau4 A ... contribution p3 G
    if sig[3] == -tau[3]:
        A = p[3] * sig[3]; G = tau[4] * A * p[3]  # from p3 G = tau4 A
        f34 = p[3] * G
    else:
        f34 = 0
    if t34 != f34: bad.append(('y (3,4)', t34, f34))
    tm = tot(y, V - 3); fm = (-p[V - 3] * tau[V - 3] * sig[V - 3]) if sig[V - 3] == tau[V - 2] else 0
    if tm != fm: bad.append(('y (-3,-2)', tm, fm))
    # fan of x
    rho = {j: s(1, 2, j, j + 1) for j in range(3, V - 1)}
    taup = {k: s(0, 1, k, 2) for k in range(3, V)}
    mapsx = {(a, c): M.negate(([y] if a else []) + (Z if c else [])) for a in (0, 1) for c in (0, 1)}
    def totx(j):
        t = 0
        for (a, c), Mm in mapsx.items():
            pp, qq, tt = Mm.fan_signs(x)
            if pp[j] == qq[j] == tt[m(j + 1)] == -tt[j]:
                t += pp[j]
        return t
    for j in range(4, V - 3):
        f = 2 * rho[j] * int(sig[j] == taup[j + 1] == -taup[j])
        if totx(j) != f: bad.append(('x free', j, totx(j), f))
    t34 = totx(3); f34 = (rho[3] * taup[4] * sig[3]) if sig[3] == sig[2] else 0
    if t34 != f34: bad.append(('x (3,4)', t34, f34))
    tA = totx(V - 3); tB = totx(V - 2)
    if abs(tA) > 1 or abs(tB) > 1: bad.append(('x Z-slots >1', tA, tB))
    if tA != 0 and sig[V - 3] != taup[V - 2]: bad.append(('x (-3,-2) condition', tA))
    if tB != 0 and sig[V - 2] != -taup[V - 2]: bad.append(('x (-2,-1) condition', tB))
    if abs(tA + tB) > 2 - int(sig[V - 3] == sig[V - 2]): bad.append(('x Z-pair bound',))
    return bad

def window_lambdas(M, W):
    """Cramer coefficients lambda_i = (-1)^i det(v_0..^v_i..v_4) for the 5 vectors W (signs)."""
    out = []
    for i in range(5):
        rows = [M.C[W[t] % M.V] for t in range(5) if t != i]
        out.append((-1) ** i * sgn(det(rows)))
    return out

def main(nmaps):
    rng = random.Random(2026)
    # 1. Lemma M
    for V in (7, 8, 9, 10, 11):
        for _ in range(20):
            ok, info = check_lemma_M(random_map(V, rng))
            assert ok, (V, info)
    print('Lemma M + w_y(slots)=w_y(def): OK on 100 random maps V=7..11')
    # 2. witness
    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sharp_V9.json')))
    V = d['V']; U = set(d['U']); P = d['points']
    C = [tuple(-v for v in (*p, 1)) if k in U else (*p, 1) for k, p in enumerate(P)]
    M = Map(C)
    hs = halfspace_sets(M)
    print('witness V=9: U in half-space sets:', frozenset(U) in hs, '; deg C (two generic u):', M.deg(random.Random(1)), M.deg(random.Random(2)),
          '; S(U) =', M.S(U, rng), '; 4b-6 =', 4 * ((V - 3) // 2) - 6)
    # which half-space sets has it / depth
    print('   half-space sets of the witness: sizes', sorted(len(h) for h in hs if 0 < len(h) <= 4))
    # 3./4./5.
    for V in (9, 11, 13):
        b = (V - 3) // 2
        for kind in ('general', 'lifted'):
            stats = dict(n=0, fail=0, slotfail=0, maxS=-99, minS=99, eqQy=0, eqQx=0, eqB3=0, eqBm=0, S_eq_4bm5=0)
            for _ in range(nmaps):
                if kind == 'general':
                    M = random_map(V, rng)
                else:
                    M = random_lifted(V, rng, U=[0, 1, 3, V - 2])   # U negated: U is a half-space set
                pc = pieces(M, rng)
                S = pc['S']
                ok = all(v == S for v in pc['S4']) and 4 * S == pc['Qy'] + pc['Qx'] + 2 * pc['B3'] + 2 * pc['Bm']
                ok &= abs(pc['Qy']) <= 2 * V - 11 - pc['e3'] and abs(pc['Qx']) <= 2 * V - 11 - pc['em']
                ok &= abs(pc['B3']) <= V - 6 + pc['e3'] and abs(pc['Bm']) <= V - 6 + pc['em']
                ok &= abs(S) <= 4 * b - 5
                if kind == 'lifted':
                    ok &= abs(M.deg(rng)) <= 4 * b - 6 and S == M.deg(rng)
                bad = slot_contrib_check(M)
                if bad:
                    stats['slotfail'] += 1; print('SLOT FAIL', V, kind, bad, M.C)
                if abs(S) == 4 * b - 5:
                    stats['S_eq_4bm5'] += 1
                    W1 = window_lambdas(M, [0, 1, 2, 3, 4]); W2 = window_lambdas(M, [-3, -2, -1, 0, 1])
                    tc = (len(set(W1)) == 1) or (len(set(W2)) == 1)
                    if not tc:
                        ok = False; print('THEOREM G(b) FAIL', V, M.C, W1, W2)
                if not ok:
                    stats['fail'] += 1; print('FAIL', V, kind, pc, M.C)
                stats['n'] += 1
                stats['maxS'] = max(stats['maxS'], S); stats['minS'] = min(stats['minS'], S)
                stats['eqQy'] += abs(pc['Qy']) == 2 * V - 11 - pc['e3']; stats['eqQx'] += abs(pc['Qx']) == 2 * V - 11 - pc['em']
                stats['eqB3'] += abs(pc['B3']) == V - 6 + pc['e3']; stats['eqBm'] += abs(pc['Bm']) == V - 6 + pc['em']
            print(f'V={V} {kind}: {stats}', flush=True)

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 100)
