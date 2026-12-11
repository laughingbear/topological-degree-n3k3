"""Referee's own exact enumerator of the cells of the arrangement of the V(V-3) great 2-spheres (hyperplanes through 0 in R^4)
spanned by the triangles {edge + vertex} of a vertex map C: C(V,4) -> S^3, with a completeness certificate.

Method (independent implementation, exact integer arithmetic on the float coordinates read as exact dyadic rationals):
  1. hyperplane normals = generalized cross products of the 3 vertices of each triangle (exact ints).
  2. rays (1-flats) = null vectors of every rank-3 triple of normals (exact), deduplicated by canonical integer form.
  3. incidence ray/hyperplane: float prefilter with relative margin 1e-9, exact integer dot product for anything closer.
  4. at each ray v: the local arrangement (hyperplanes D through v, rank 3) is enumerated through its own rays:
     for each 2-flat L through v (identified exactly by the set E of hyperplanes containing it) take u in L independent of v;
     signs of D\E on u are exact and nonzero; the hyperplanes in E are lines in the oriented 2-plane P = L^perp, sorted by
     angle exactly (cross(a,b) := det(a,b,v,u)); the 2k sectors around u are the sign vectors tau_i(+-) ; the local regions
     are (+-sigma_u on D\E, +-tau_i on E) and the full cells are +-(sigma_v on the rest, local region).
  5. every cell = pointed cone => has an extreme ray => is found at step 4; completeness is CERTIFIED by Zaslavsky's theorem:
     #regions = sum over flats |mu(0,X)|, computed from the exact flat data (hyperplanes, 2-flats with multiplicities,
     rays with their 2-flats). Also per ray: #local regions found must equal 2|mu(v)|.
  6. for every cell, N (package definition), N_fix (odd-V offset-1 leftover fix), N' (free matching) are evaluated from the
     sign vector via the W_n lookup; minimal cells get a float witness direction, re-verified numerically.
Usage: python3 -I exact_enum.py map.npy [--save out.npz]
"""
import sys, itertools, time, math, functools
from fractions import Fraction
import numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import facets, triangles, RowStructure, W_from_signs, facet_index

def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))
def gencross(a, b, c):
    """vector x in Z^4 with x.a = x.b = x.c = 0 (x = *(a^b^c)); zero iff a,b,c dependent."""
    res = []
    for k in range(4):
        idx = [i for i in range(4) if i != k]
        m = det3([a[i] for i in idx], [b[i] for i in idx], [c[i] for i in idx])
        res.append(m if k % 2 == 1 else -m)
    return tuple(res)
def det4(a, b, c, d):
    return sum(((-1)**k) * a[k] * det3([b[i] for i in range(4) if i != k], [c[i] for i in range(4) if i != k], [d[i] for i in range(4) if i != k]) for k in range(4))
def canon(x):
    g = 0
    for t in x: g = math.gcd(g, abs(t))
    if g == 0: return None
    x = tuple(t // g for t in x)
    for t in x:
        if t != 0:
            return x if t > 0 else tuple(-s for s in x)
def dot(a, b): return sum(p*q for p, q in zip(a, b))
def sgn(x): return (x > 0) - (x < 0)
def parallel(a, b):
    return all(a[i]*b[j] - a[j]*b[i] == 0 for i in range(4) for j in range(i+1, 4))

def fl(v):
    """float vector of an integer vector, scaled by a power of two to avoid overflow (sign/direction only)."""
    b = max(abs(x).bit_length() for x in v); sh = max(0, b - 400)
    return [float(x >> sh) if sh else float(x) for x in v]

def exact_ints(C):
    fr = [[Fraction(float(x)) for x in row] for row in C]
    den = 1
    for row in fr:
        for x in row: den = den * x.denominator // math.gcd(den, x.denominator)
    return [tuple(int(x * den) for x in row) for row in fr]

def enumerate_cells(C, log=print, want_hist=True):
    t0 = time.time(); V = len(C); Z = exact_ints(C)
    T, tid = triangles(V); m = len(T)
    H = [gencross(Z[a], Z[b], Z[c]) for (a, b, c) in T]
    assert all(any(h) for h in H), "degenerate triangle"
    keys = [canon(h) for h in H]
    assert len(set(keys)) == m, "two triangles span the same hyperplane (degenerate map)"
    Hf = np.array([fl(h) for h in H]); Hn = Hf / np.linalg.norm(Hf, axis=1)[:, None]; Habs = np.abs(Hn)
    # --- rays
    rays = {}
    for (i, j, k) in itertools.combinations(range(m), 3):
        v = gencross(H[i], H[j], H[k])
        if not any(v): continue
        kk = canon(v)
        if kk not in rays: rays[kk] = None
    rays = list(rays.keys()); R = len(rays)
    log(f"  V={V}: {m} hyperplanes, {R} rays (from {math.comb(m,3)} triples) [{time.time()-t0:.0f}s]")
    # --- incidences and signs of rays against hyperplanes (float with exact fallback)
    exact_calls = 0; min_rel_nonzero = 1.0
    RF = np.array([fl(v) for v in rays]); RF /= np.linalg.norm(RF, axis=1)[:, None]
    DOT = RF @ Hn.T; SC = np.abs(RF) @ Habs.T; REL = np.abs(DOT) / SC
    SIGN = np.sign(DOT).astype(np.int8)
    close = REL < 1e-9
    for a, b in zip(*np.nonzero(close)):
        d = dot(rays[a], H[b]); exact_calls += 1; SIGN[a, b] = sgn(d)
    nz = REL[~close]; min_rel_nonzero = nz.min() if nz.size else 1.0
    log(f"  incidence: {exact_calls} exact checks, smallest float-decided relative dot {min_rel_nonzero:.2e} [{time.time()-t0:.0f}s]")
    # --- per ray local enumeration
    seen = {}; cells_order = []      # sign vector bytes -> index
    flats2 = {}                      # frozenset E -> k_L
    mu_sum = 0; local_mismatch = 0; witness = {}
    for ri, v in enumerate(rays):
        sv = SIGN[ri]; D = [s for s in range(m) if sv[s] == 0]; kv = len(D)
        assert kv >= 3
        # 2-flats through v: group pairs by E
        Lsets = {}
        for a, b in itertools.combinations(D, 2):
            found = None
            for E in Lsets:
                if a in E and b in E: found = E; break
            if found is not None: continue
            # all c in D with H_c in span(H_a, H_b): the 3x4 matrix has rank 2 <=> gencross-type test: all 3x3 minors 0
            E = []
            for c in D:
                rows3 = [H[a], H[b], H[c]]
                if all(det3([rows3[0][i] for i in idx], [rows3[1][i] for i in idx], [rows3[2][i] for i in idx]) == 0
                       for idx in itertools.combinations(range(4), 3)): E.append(c)
            E = frozenset(E); Lsets[E] = (a, b)
        locset = set(); local_regions = []
        for E, (a, b) in Lsets.items():
            kL = len(E); flats2[E] = kL
            u = None
            for g in ((1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1), (1,1,0,0), (1,0,1,0)):
                cand = gencross(H[a], H[b], g)
                if any(cand) and not parallel(cand, v): u = cand; break
            assert u is not None
            sig_u = {s: sgn(dot(u, H[s])) for s in D if s not in E}
            assert all(sig_u.values())
            # sort E by angle in P (mod pi): representative n_s with angle in [0,pi) relative to H[a]
            def cross(x, y): return det4(x, y, v, u)
            reps = {}
            for s in E:
                n = H[s]; c = cross(H[a], n)
                if c < 0 or (c == 0 and dot(H[a], n) < 0): n = tuple(-t for t in n)
                reps[s] = n
            # group by parallel, then sort groups by cross sign
            groups = []
            for s in E:
                for G in groups:
                    if cross(reps[G[0]], reps[s]) == 0: G.append(s); break
                else: groups.append([s])
            groups.sort(key=functools.cmp_to_key(lambda G1, G2: -sgn(cross(reps[G1[0]], reps[G2[0]]))))
            k = len(groups)
            for i, G in enumerate(groups):
                ni = reps[G[0]]
                tau = {}
                for s in E:
                    if s in G: tau[s] = -sgn(dot(ni, H[s]))
                    else: tau[s] = sgn(cross(ni, H[s]))
                assert all(tau.values())
                for eu in (1, -1):
                    for et in (1, -1):
                        loc = tuple((eu * sig_u[s]) if s in sig_u else (et * tau[s]) for s in D)
                        if loc in locset: continue
                        locset.add(loc); local_regions.append((loc, E, u, ni, eu, et))
        # per-ray Zaslavsky check: #local regions = 2|mu_v|, mu_v = -(1 - k_v + sum_L (k_L - 1))
        SL = sum(len(E) - 1 for E in Lsets); mu_v = -(1 - kv + SL)
        mu_sum += abs(mu_v)
        if len(locset) != 1 + kv + SL + abs(mu_v): local_mismatch += 1   # Zaslavsky for the rank-3 local arrangement
        # full cells
        base = sv.copy()
        for loc, E, u, ni, eu, et in local_regions:
            full = base.copy(); full[D] = loc
            for sign in (1, -1):
                f = (sign * full)
                key = np.packbits(f > 0).tobytes()
                if key not in seen:
                    seen[key] = len(cells_order); cells_order.append(f.astype(np.int8))
                    witness[len(cells_order) - 1] = (ri, u, ni, eu, et, sign)
        if (ri + 1) % 20000 == 0: log(f"    ray {ri+1}/{R}: {len(cells_order)} cells so far [{time.time()-t0:.0f}s]")
    # --- global Zaslavsky count
    S2 = sum(kL - 1 for kL in flats2.values())
    mu_top = -(1 - m + S2 + (-mu_sum))        # sum_v mu_v = -mu_sum (each mu_v <= 0 ... check sign below)
    # mu_v = -(1 - k_v + sum(k_L-1)) ; for a rank-3 vertex this is <= 0? (1 - k_v + sum(k_L - 1)) >= 0 ; yes (it's #regions/2 of the link)
    r_zas = 1 + m + S2 + mu_sum + abs(mu_top)
    ncells = len(cells_order)
    log(f"  cells enumerated: {ncells}; Zaslavsky count: {r_zas} (m={m}, 2-flats={len(flats2)}, sum(k_L-1)={S2}, sum|mu_v|={mu_sum}, |mu_top|={abs(mu_top)}); "
        f"per-ray local-count mismatches: {local_mismatch} [{time.time()-t0:.0f}s]")
    return dict(cells=np.array(cells_order, dtype=np.int8), rays=rays, H=H, Hf=Hf, witness=witness, zaslavsky=r_zas, ncells=ncells,
                local_mismatch=local_mismatch, nflats2=len(flats2), T=T)

def evaluate(C, res, log=print):
    V = len(C); T = res['T']; cells = res['cells']; m = len(T)
    # face data from the SAME hyperplane normals (float versions), pattern signs exact-ish (large margins expected)
    Hf = res['Hf']; Hn = Hf / np.linalg.norm(Hf, axis=1)[:, None]
    tid = {tr: k for k, tr in enumerate(T)}
    FACE = []; PAT = []
    for t in facets(V):
        fi = []; pi = []
        for mm in t:
            tr = tuple(sorted(set(t) - {mm})); k = tid[tr]; fi.append(k); pi.append(int(np.sign(C[mm] @ Hn[k])))
        FACE.append(fi); PAT.append(pi)
    FACE = np.array(FACE); PAT = np.array(PAT)
    pos = np.array([np.linalg.det(C[list(t)]) > 0 for t in facets(V)])
    # exact re-check of PAT and pos with integer arithmetic (the float versions must agree)
    Z = exact_ints(C); H = res['H']
    PATx = np.array([[sgn(dot(Z[mm], H[tid[tuple(sorted(set(t) - {mm}))]])) for mm in t] for t in facets(V)])
    posx = np.array([det4(*[Z[i] for i in t]) > 0 for t in facets(V)])
    assert (np.sign(np.einsum('ij,ij->i', C[[t[0] for t in facets(V)]], Hn[FACE[:, 0]])) != 0).all()
    assert (PATx == PAT).all() and (posx == pos).all(), "float/exact disagreement in facet signs or face patterns"
    log(f"  exact check of facet signs and face patterns: OK")
    RS = RowStructure(V)
    Np = []; Nf = []; Npr = []
    for c0 in range(0, len(cells), 100000):
        sg = cells[c0:c0+100000]; W = W_from_signs(sg, FACE, PAT); a, b, c = RS.counts(W, pos); Np.append(a); Nf.append(b); Npr.append(c)
    Np = np.concatenate(Np); Nf = np.concatenate(Nf); Npr = np.concatenate(Npr)
    def hist(x): u, c = np.unique(x, return_counts=True); return {int(a): int(b) for a, b in zip(u, c)}
    log(f"  deg={degree_of(C)}, q={int((~pos).sum())}, F={len(pos)}; min N(package)={Np.min()} in {int((Np==Np.min()).sum())} cells; "
        f"min N_fix={Nf.min()} in {int((Nf==Nf.min()).sum())} cells; min N'={Npr.min()} in {int((Npr==Npr.min()).sum())} cells")
    log(f"  hist N: {hist(Np)}"); log(f"  hist N_fix: {hist(Nf)}"); log(f"  hist N': {hist(Npr)}")
    return Np, Nf, Npr, FACE, PAT, pos

def degree_of(C):
    from reflib import degree; return degree(C)

def witness_direction(res, idx, C):
    """float direction in cell idx, built from the ray/2-flat/sector data; verified against the cell's sign vector."""
    ri, u, ni, eu, et, sign = res['witness'][idx]; v = res['rays'][ri]; Hf = res['Hf']
    vf = np.array(fl(v)); vf /= np.linalg.norm(vf)
    uf = np.array(fl(u)); uf -= (uf @ vf) * vf; uf /= np.linalg.norm(uf)
    # sector direction in P = span(H_a,H_b) = L^perp: d = rot90(n_i) - eps n_i ; rot90 within P with orientation det(., ., v, u)
    nf = np.array(fl(ni)); nf -= (nf @ vf) * vf; nf -= (nf @ uf) * uf; nf /= np.linalg.norm(nf)
    # orthonormal basis of P: nf and pf (pf perpendicular to nf, vf, uf); orientation: det(nf, pf, vf, uf) > 0 => pf = rot90(nf)
    M = np.linalg.svd(np.array([vf, uf, nf]))[2][-1]; pf = M if np.linalg.det(np.array([nf, M, vf, uf])) > 0 else -M
    d = pf - 1e-3 * nf
    n = sign * (vf + 1e-4 * eu * uf + 1e-8 * et * d)
    sgv = np.sign(n @ Hf.T).astype(np.int8)
    ok = (sgv == res['cells'][idx]).all()
    margin = (np.abs(n @ Hf.T) / (np.abs(n) @ np.abs(Hf).T)).min()
    return n / np.linalg.norm(n), bool(ok), float(margin)

if __name__ == "__main__":
    fn = sys.argv[1]; C = np.load(fn); C = C / np.linalg.norm(C, axis=1)[:, None]
    print(f"== {fn}: V={len(C)} ==", flush=True)
    res = enumerate_cells(C, log=lambda s: print(s, flush=True))
    Np, Nf, Npr, FACE, PAT, pos = evaluate(C, res, log=lambda s: print(s, flush=True))
    # witnesses for the minimal cells of N and N' (up to 5 each), verified numerically
    for name, arr in (("N", Np), ("N_fix", Nf), ("N'", Npr)):
        idxs = np.nonzero(arr == arr.min())[0][:5]
        for idx in idxs:
            n, ok, margin = witness_direction(res, int(idx), C)
            from reflib import W_direct, signs
            W = W_direct(C, n); RS = RowStructure(len(C)); a, b, c = RS.counts(W[None], pos)
            print(f"  witness for min {name}={arr.min()} (cell {idx}): n = {np.round(n, 6).tolist()}; sign-vector match {ok}, min rel. margin {margin:.1e}; "
                  f"direct recomputation at n: N={a[0]}, N_fix={b[0]}, N'={c[0]}", flush=True)
    if "--save" in sys.argv:
        out = sys.argv[sys.argv.index("--save") + 1]
        np.savez_compressed(out, cells=res['cells'], N=Np, Nfix=Nf, Nprime=Npr)
