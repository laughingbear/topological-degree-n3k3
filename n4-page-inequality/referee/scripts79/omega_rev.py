"""Driver: independent Omega_min / Omega_max, chain identity checks, F1 bound check."""
import sys, json, random, time
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from chain import Arr, solve


def hp_crossings(H, qs, Hp, r):
    """all crossings of H' with each S_k: list per k of (l, iota, inW, t-sign, point)"""
    n = len(H); out = []
    for k in range(n):
        vk, vk1, q = H[k], H[(k+1) % n], qs[k]
        L = []
        for l in range(n):
            a, b = Hp[l], Hp[(l+1) % n]
            d0, d1 = Dk(H, qs, k, a), Dk(H, qs, k, b)
            if d0 == 0 or d1 == 0:
                raise Degen
            if (d0 > 0) == (d1 > 0):
                continue
            c = add(scal(abs(d1), a), scal(abs(d0), b))
            al, be, t = coords(vk, vk1, q, c, r)
            if 0 in (al, be, t):
                raise Degen
            inW = al < 0 and be < 0 and t < 0
            L.append((l, 1 if d1 > 0 else -1, inW, sg(t), c))
        out.append(L)
    return out


def analyse(H, qs, seed=0, M=10**6, mode='window', pts=None, do_max=True, check_loops=3, M2=10**12):
    t0 = time.time()
    n = len(H)
    x = x_of(H, seed)
    if x < 0:
        H = [(-a, b, c, d) for (a, b, c, d) in H]; qs = [(-a, b, c, d) for (a, b, c, d) in qs]
        if pts: pts = [(-a, b, c, d) for (a, b, c, d) in pts]
        x = x_of(H, seed)
    rng = random.Random(seed + 7)
    r = rvec(rng, 10**7)
    arr = Arr(H, qs, seed, pts=pts)
    o = rvec(rng, 10**9)
    arr.lambdas(o)
    Hp = pushoff(H, M)
    cr = hp_crossings(H, qs, Hp, r)
    # designated crossings + location (and robustness vs a much smaller pushoff)
    Hp2 = pushoff(H, M2)
    cr2 = hp_crossings(H, qs, Hp2, r)
    wts = {}; ND = 0; mism = 0
    allloc = []
    for k in range(n):
        assert len(cr[k]) == len(cr2[k])
        for (l, io, inW, ts, c), (l2, io2, inW2, ts2, c2) in zip(cr[k], cr2[k]):
            assert l == l2 and io == io2
            j = arr.locate(k, c); j2 = arr.locate(k, c2)
            if (j != j2 or inW != inW2) and l not in (k, (k-1) % n, (k+1) % n):
                mism += 1
            allloc.append((k, l, io, inW, ts, j))
            nonadj = l not in (k, (k-1) % n, (k+1) % n)
            des = nonadj and io == -1 and (inW if mode == 'window' else ts < 0)
            if des:
                wts[j] = wts.get(j, 0) + 1; ND += 1
    res = {'n': n, 'x': x, 'chambers': len(arr.ch), 'subfaces': len(arr.sub), 'ND': ND, 'loc_mismatch_M_vs_M2': mism}
    # tip counts
    tc = [tip_counts(H, qs, k, r) for k in range(n)]
    res['Sphi'] = sum(t['phi'] for t in tc); res['SP'] = sum(t['P'] for t in tc)
    res['SNmOutW'] = sum(t['NmOutW'] for t in tc); res['tau'] = tau_minus(H, qs)
    adjcross = sum(1 for (k, l, io, inW, ts, j) in allloc if l in ((k-1) % n, (k+1) % n))
    res['adj_crossings'] = adjcross
    own = [(k, io) for (k, l, io, inW, ts, j) in allloc if l == k]
    res['own_minus'] = sum(1 for k, io in own if io == -1)
    val, F = solve(arr, wts)
    if val is None:
        res['feasible'] = False; return res
    res['feasible'] = True; res['Omega_min'] = val
    lpval, _ = (None, None)
    Zs = arr.Z(F)
    # chain identity: sum over H' crossings of Z * iota == x
    I = sum(Zs[j]*io for (k, l, io, inW, ts, j) in allloc)
    res['I_Hprime_Z'] = I
    # side of -1 next to the base: for split faces Z(t+)-Z(t-)
    jumps = set()
    for (k, sv, ts, m), z in zip(arr.sub, Zs):
        if ts == 1:
            jumps.add(z - Zs[arr.sidx[(k, sv, -1)]])
    res['jump_tplus_minus_tminus'] = sorted(jumps)
    # random loops: sum Z iota == lk(C, -H)
    bad = 0
    for i in range(check_loops):
        C = [rvec(rng, 10**6) for _ in range(5)]
        crC = []
        for k in range(n):
            for l in range(5):
                a, b = C[l], C[(l+1) % 5]
                d0, d1 = Dk(H, qs, k, a), Dk(H, qs, k, b)
                if (d0 > 0) != (d1 > 0):
                    c = add(scal(abs(d1), a), scal(abs(d0), b))
                    crC.append((k, 1 if d1 > 0 else -1, arr.locate(k, c)))
        IC = sum(Zs[j]*io for (k, io, j) in crC)
        lkC = lk_cone([scal(10**3, v) for v in C], [neg(scal(10**3, v)) for v in H], rvec(rng, 10**9))
        if IC != lkC:
            bad += 1
    res['loop_identity_fail'] = bad
    # F1 bound pieces
    Om = val
    res['F1_rhs_phi'] = res['Sphi'] + res['tau'] + Om
    res['F1_rhs_NmOutW'] = res['SNmOutW'] + res['tau'] + Om
    res['F1_ok'] = x <= res['F1_rhs_NmOutW'] <= res['F1_rhs_phi']
    if do_max:
        vmax, _ = solve(arr, wts, maximize=True)
        res['Omega_max'] = vmax
    res['secs'] = round(time.time() - t0, 1)
    return res


def load(path):
    import json
    d = json.load(open(path))
    H = [tuple(p) for p in d['H']]
    q = d.get('apexes') or d.get('q')
    return H, ([tuple(p) for p in q] if q else None)


if __name__ == '__main__':
    H, qs = load(sys.argv[1])
    print(json.dumps(analyse(H, qs)), flush=True)
