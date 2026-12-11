"""Streaming (min-only, chunked) version of exact_enum.py for V >= 17: same exact per-ray local enumeration, no global cell set.
The minimum of N, N_fix, N' over ALL cells is exact (every cell is incident to a ray and all local cells at every ray are enumerated,
per-ray completeness checked by the rank-3 Zaslavsky count); the Zaslavsky count of the whole arrangement is still computed from
the exact flat data (so the total number of cells is known), but cells are not deduplicated globally (cell-incidence counts only).
usage: python3 -I exact_min_stream.py map.npy"""
import sys, itertools, time, math, functools
import numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_enum import fl, det3, gencross, det4, canon, dot, sgn, parallel, exact_ints
from reflib import facets, triangles, RowStructure, W_from_signs, degree
P1, P2 = (1 << 61) - 1, (1 << 89) - 1
def fl(v):
    """float vector of an integer vector, scaled by a power of two to avoid overflow (sign/direction only)."""
    b = max(abs(x).bit_length() for x in v); sh = max(0, b - 400)
    return [float(x >> sh) if sh else float(x) for x in v]
def hkey(x): return (tuple(t % P1 for t in x), tuple(t % P2 for t in x))

def run(C, log=print):
    t0 = time.time(); V = len(C); Z = exact_ints(C); T, tid = triangles(V); m = len(T)
    H = [gencross(Z[a], Z[b], Z[c]) for (a, b, c) in T]
    assert len({canon(h) for h in H}) == m
    Hf = np.array([fl(h) for h in H]); Hn = Hf / np.linalg.norm(Hf, axis=1)[:, None]; Habs = np.abs(Hn)
    FACE = []; PAT = []
    for t in facets(V):
        fi = []; pi = []
        for mm in t:
            tr = tuple(sorted(set(t) - {mm})); k = tid[tr]; fi.append(k); pi.append(sgn(dot(Z[mm], H[k])))
        FACE.append(fi); PAT.append(pi)
    FACE = np.array(FACE); PAT = np.array(PAT); pos = np.array([det4(*[Z[i] for i in t]) > 0 for t in facets(V)]); RS = RowStructure(V)
    # rays, deduplicated by a 150-bit double-modular key of the canonical integer form
    rays = {}
    for (i, j, k) in itertools.combinations(range(m), 3):
        v = gencross(H[i], H[j], H[k])
        if not any(v): continue
        kk = canon(v); hk = hkey(kk)
        if hk not in rays: rays[hk] = kk
    rays = list(rays.values()); R = len(rays)
    log(f"  V={V}: {m} hyperplanes, {R} rays (from {math.comb(m,3)} triples) [{time.time()-t0:.0f}s]")
    best = {'N': (10**9, None), 'N_fix': (10**9, None), "N'": (10**9, None)}; counts = {'N': {}, 'N_fix': {}, "N'": {}}
    flats2 = {}; mu_sum = 0; local_mismatch = 0; total_inc = 0; exact_calls = 0; minrel = 1.0
    CH = 50000
    buf = []; bufmeta = []
    def flush():
        nonlocal buf, bufmeta, total_inc
        if not buf: return
        L = np.array(buf, dtype=np.int8); W = W_from_signs(L, FACE, PAT); a, b, c = RS.counts(W, pos); total_inc += len(L)
        for name, arr in (('N', a), ('N_fix', b), ("N'", c)):
            u, cnt = np.unique(arr, return_counts=True)
            for uu, cc in zip(u.tolist(), cnt.tolist()): counts[name][uu] = counts[name].get(uu, 0) + cc
            k = int(arr.argmin())
            if arr[k] < best[name][0]: best[name] = (int(arr[k]), (L[k].copy(), bufmeta[k]))
        buf = []; bufmeta = []
    for c0 in range(0, R, CH):
        chunk = rays[c0:c0 + CH]
        RF = np.array([fl(v) for v in chunk]); RF /= np.linalg.norm(RF, axis=1)[:, None]
        DOT = RF @ Hn.T; SC = np.abs(RF) @ Habs.T; REL = np.abs(DOT) / SC; SIGN = np.sign(DOT).astype(np.int8); close = REL < 1e-9
        for a, b in zip(*np.nonzero(close)):
            SIGN[a, b] = sgn(dot(chunk[a], H[b])); exact_calls += 1
        nz = REL[~close]; minrel = min(minrel, nz.min()) if nz.size else minrel
        del DOT, SC, REL, RF
        for li, v in enumerate(chunk):
            sv = SIGN[li]; D = [s for s in range(m) if sv[s] == 0]; kv = len(D)
            Lsets = {}
            for a, b in itertools.combinations(D, 2):
                if any(a in E and b in E for E in Lsets): continue
                E = []
                for c in D:
                    rows3 = [H[a], H[b], H[c]]
                    if all(det3([rows3[0][i] for i in idx], [rows3[1][i] for i in idx], [rows3[2][i] for i in idx]) == 0
                           for idx in itertools.combinations(range(4), 3)): E.append(c)
                E = frozenset(E); Lsets[E] = (a, b)
            locset = set()
            for E, (a, b) in Lsets.items():
                flats2[E] = len(E); u = None
                for g in ((1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1), (1,1,0,0), (1,0,1,0)):
                    cand = gencross(H[a], H[b], g)
                    if any(cand) and not parallel(cand, v): u = cand; break
                sig_u = {s: sgn(dot(u, H[s])) for s in D if s not in E}
                def cross(x, y): return det4(x, y, v, u)
                reps = {}
                for s in E:
                    n = H[s]; cc = cross(H[a], n)
                    if cc < 0 or (cc == 0 and dot(H[a], n) < 0): n = tuple(-t for t in n)
                    reps[s] = n
                groups = []
                for s in E:
                    for G in groups:
                        if cross(reps[G[0]], reps[s]) == 0: G.append(s); break
                    else: groups.append([s])
                groups.sort(key=functools.cmp_to_key(lambda G1, G2: -sgn(cross(reps[G1[0]], reps[G2[0]]))))
                for i, G in enumerate(groups):
                    ni = reps[G[0]]; tau = {s: (-sgn(dot(ni, H[s])) if s in G else sgn(cross(ni, H[s]))) for s in E}
                    for eu in (1, -1):
                        for et in (1, -1):
                            loc = tuple((eu * sig_u[s]) if s in sig_u else (et * tau[s]) for s in D)
                            if loc in locset: continue
                            locset.add(loc); full = sv.copy(); full[D] = loc
                            buf.append(full); bufmeta.append((c0 + li, u, ni, eu, et, 1)); buf.append(-full); bufmeta.append((c0 + li, u, ni, eu, et, -1))
            SL = sum(len(E) - 1 for E in Lsets); mu_v = -(1 - kv + SL); mu_sum += abs(mu_v)
            if len(locset) != 1 + kv + SL + abs(mu_v): local_mismatch += 1
            if len(buf) >= CH: flush()
        log(f"    rays {min(c0+CH, R)}/{R}: incidences {total_inc + len(buf)}, best so far N={best['N'][0]} N_fix={best['N_fix'][0]} N'={best[chr(78)+chr(39)][0]} [{time.time()-t0:.0f}s]")
    flush()
    S2 = sum(kL - 1 for kL in flats2.values()); mu_top = -(1 - m + S2 - mu_sum); r_zas = 1 + m + S2 + mu_sum + abs(mu_top)
    log(f"  DONE: Zaslavsky cell count {r_zas}; cell-incidences evaluated {total_inc}; per-ray mismatches {local_mismatch}; exact incidence checks {exact_calls}, "
        f"smallest float-decided relative dot {minrel:.1e}; deg={degree(C)} q={int((~pos).sum())} [{time.time()-t0:.0f}s]")
    for name in ('N', 'N_fix', "N'"):
        log(f"  exact min {name} = {best[name][0]}; incidence histogram {dict(sorted(counts[name].items()))}")
    return best, rays, Hf

if __name__ == "__main__":
    fn = sys.argv[1]; C = np.load(fn); C = C / np.linalg.norm(C, axis=1)[:, None]
    print(f"== {fn}: V={len(C)} ==", flush=True)
    best, rays, Hf = run(C, log=lambda s: print(s, flush=True))
    # witness directions for the minima (numerical re-check)
    from reflib import W_direct, signs
    RS = RowStructure(len(C)); pos = signs(C) > 0
    for name in ('N', 'N_fix', "N'"):
        val, (cell, (ri, u, ni, eu, et, sign)) = best[name]; v = rays[ri]
        vf = np.array(fl(v)); vf /= np.linalg.norm(vf)
        uf = np.array(fl(u)); uf -= (uf @ vf) * vf; uf /= np.linalg.norm(uf)
        nf = np.array(fl(ni)); nf -= (nf @ vf) * vf; nf -= (nf @ uf) * uf; nf /= np.linalg.norm(nf)
        M = np.linalg.svd(np.array([vf, uf, nf]))[2][-1]; pf = M if np.linalg.det(np.array([nf, M, vf, uf])) > 0 else -M
        n = sign * (vf + 1e-4 * eu * uf + 1e-8 * et * (pf - 1e-3 * nf)); n /= np.linalg.norm(n)
        ok = (np.sign(n @ Hf.T).astype(np.int8) == cell).all(); W = W_direct(C, n); a, b, c = RS.counts(W[None], pos)
        print(f"  witness for min {name}={val}: n = {np.round(n, 6).tolist()}; sign-vector match {ok}; direct recomputation N={a[0]} N_fix={b[0]} N'={c[0]}", flush=True)
