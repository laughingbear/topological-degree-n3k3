"""Item 5 (E2): p348_V17_minfx4_deg23.npy.  Own exact cell enumeration of N' next to every vertex.
Near n = C_v + eps*delta (delta in C_v^perp): facets t not containing v keep their W-membership (= fixed part, decided by
+-C_v in cone, with exact rational re-check), facets t containing v have n in cone(C_t) iff delta lies in the projected
cone of C_{t minus v} (and -n never).  So N'(cell) = sum_e max(0, W_e^{fix,+}(v) + L_e^+(delta) - h), with L_e^+(delta)
the number of positive facets of row e containing v whose projected spherical triangle contains delta.  The cells are the
faces of the arrangement of the great circles through pairs of projected points; every face of an arrangement of >= 2
great circles in general position has a vertex, so probing every sector around every arrangement vertex visits every face.
Cross-check: the same quantity evaluated directly in 4D at n = C_v + 1e-7 delta with ref4lib.Nprime."""
import sys, itertools, numpy as np
from fractions import Fraction
sys.path.insert(0, '/home/claude/ref')
from ref4lib import *
from ref4lib import _det4

def local_cells(C, v, s, rad=1e-5, seed=0):
    V = len(C); FA = facets(V); h = (V - 2) // 2; R = row_lists(V)
    u = C[v]; B = perp_basis(u)
    P = C @ B.T                                            # projections, (V,3)
    idx = np.where((FA == v).any(1))[0]
    tri = []; tri_rows = []
    for f in idx:
        t = FA[f]; others = [m for m in t if m != v]
        tri.append(others); tri_rows.append(f)
    # fixed part per row
    L = coords(signs_and_inv(C)[1], u[None])[:, 0, :]
    notv = ~(FA == v).any(1)
    Wfix = notv & ((L > 0).all(1) | (L < 0).all(1)) & (s > 0)
    Rarr = np.array(R); fixcnt = Wfix.astype(int)[Rarr].sum(1)      # (V,)
    # great circles: pairs appearing in some triangle
    pairs = sorted({tuple(sorted(pq)) for tr in tri for pq in itertools.combinations(tr, 2)})
    G = np.array([np.cross(P[p], P[q]) for p, q in pairs]); G /= np.linalg.norm(G, axis=1)[:, None]
    # arrangement vertices
    pts = []
    for i, j in itertools.combinations(range(len(G)), 2):
        c = np.cross(G[i], G[j]); nc = np.linalg.norm(c)
        if nc > 1e-9: pts += [c / nc, -c / nc]
    pts = np.unique(np.round(np.array(pts), 8), axis=0)
    probes = []
    for p in pts:
        p = p / np.linalg.norm(p)
        thru = [g for g in G if abs(g @ p) < 1e-6]
        e1 = np.cross(p, thru[0]); e1 /= np.linalg.norm(e1); e2 = np.cross(p, e1)
        angs = []
        for g in thru:
            tg = np.cross(g, p); tg /= np.linalg.norm(tg)
            a = np.arctan2(tg @ e2, tg @ e1); angs += [a % (2 * np.pi), (a + np.pi) % (2 * np.pi)]
        angs = np.sort(np.array(angs))
        mids = (angs + np.roll(angs, -1)) / 2; mids[-1] = (angs[-1] + angs[0] + 2 * np.pi) / 2
        for a in mids:
            d = np.cos(a) * e1 + np.sin(a) * e2
            probes.append(p + rad * d)
    rng = np.random.default_rng(seed)
    probes = np.vstack([np.array(probes), rng.standard_normal((400, 3))])
    probes /= np.linalg.norm(probes, axis=1)[:, None]
    # link part: for each probe delta, which projected triangles contain it (lam > 0 in the 3x3 system)
    T = np.array([P[tr] for tr in tri])                      # (m,3,3)
    Tinv = np.linalg.inv(np.transpose(T, (0, 2, 1)))
    lam = np.einsum('mij,nj->mni', Tinv, probes)              # (m,N,3)
    assert np.abs(lam).min() > 1e-9, 'probe on a circle'
    inside = (lam > 0).all(2)                                 # (m,N)
    rowof = np.array([FA[f][0] if FA[f][0] != v and (FA[f][1] % V) != v else FA[f][2] for f in tri_rows])  # row (edge) not containing v? no: both rows matter
    # a facet t containing v lies in two rows: (a,a+1) and (c,c+1); one of them contains v. N' counts W_e^+ for EVERY row e,
    # so the facet contributes to both of its rows.
    Ncell = []
    fac_rows = np.array([[FA[f][0], FA[f][2]] for f in tri_rows])   # rows a and c of each facet
    pos = np.array([s[f] > 0 for f in tri_rows])
    for n_ in range(probes.shape[0]):
        cnt = fixcnt.copy()
        for m_ in np.where(inside[:, n_] & pos)[0]:
            cnt[fac_rows[m_, 0]] += 1; cnt[fac_rows[m_, 1]] += 1
        Ncell.append(int(np.maximum(cnt - h, 0).sum()))
    Ncell = np.array(Ncell)
    return Ncell, probes, B, len(G), len(pts), int(np.maximum(fixcnt - h, 0).sum())

if __name__ == '__main__':
    C = unit(np.load('/home/claude/pkg/batch4-review-2026-12-10/code/p347/run2/p348_V17_minfx4_deg23.npy', allow_pickle=False))
    C, d = orient(C); V = len(C); k = (V - 3) // 2; D = k * (k + 1) // 2
    s, Minv, _ = signs_and_inv(C); q = int((s < 0).sum())
    print(f'V={V} k={k} D={D} deg={d} (threshold D-(k-1)={D-(k-1)}) q={q}')
    print('claimed fx = (7, 5, 7, 4, 10, 4, 7, 4, 7, 6, 4, 4, 4, 5, 4, 4, 4); claimed min N\' next to every vertex >= 4, = 4 at the minimising vertices')
    FX = []; NMIN = []
    for v in range(V):
        f, cnt = fx(C, v, s, Minv); FX.append(f)
        Ncell, probes, B, ncirc, nverts, fixN = local_cells(C, v, s)
        assert fixN == f
        # 4D cross-check of a sample of cells (the minimising one and 30 random)
        sel = [int(np.argmin(Ncell))] + list(np.random.default_rng(v).choice(len(Ncell), 30, replace=False))
        U = unit(C[v][None] + 1e-7 * (probes[sel] @ B))
        N4, mg = Nprime(C, U, s, Minv)
        assert (N4 == Ncell[sel]).all(), (v, N4, Ncell[sel])
        NMIN.append(int(Ncell.min()))
        xv = vertex_raw(C, v, s, Minv)
        print(f'v={v:2d}: fx={f:2d}  exact-cell min N\' = {Ncell.min():2d} (max {Ncell.max()}, {len(Ncell)} probes, {ncirc} circles, {nverts} arrangement vertices; 4D cross-check ok, min |lam| {mg:.1e})  x_v={xv["x"]} w_v={link_degree_raw(C, v, s)}')
    print('fx =', tuple(FX), ' min fx =', min(FX))
    print('min N\' next to each vertex =', tuple(NMIN), ' => min over vertices =', min(NMIN))
    # exact rational re-check of the fixed part at the min-fx vertices
    for v in [i for i, f in enumerate(FX) if f == min(FX)][:3]:
        x, P_, Q_, mg = exact_vertex(C, v)
        print(f'   exact rational check v={v}: x_v={x} fixP={P_} fixQ={Q_} min |Cramer coeff| = {mg:.2e}  (float x_v = {vertex_raw(C, v, s, Minv)["x"]})')
    # stability under perturbation of size 1e-7 (claimed: same under 200 perturbations)
    rng = np.random.default_rng(3); same = 0
    for _ in range(50):
        C2 = unit(C + 1e-7 * rng.standard_normal(C.shape))
        if [fx(C2, v)[0] for v in range(V)] == FX and deg_raw(C2) == d: same += 1
    print(f'fx vector and deg unchanged under {same}/50 perturbations of size 1e-7')
    # edge midpoints and random directions
    print('\n--- edge midpoints C_v + C_{v+1}: min N\' in adjacent cells (4D evaluation at rho + 1e-7 delta, sector probes + random) ---')
    _, Nrm = None, None
    tris = sorted({tuple(sorted(tr)) for t in facets(V) for tr in itertools.combinations(t, 3)})
    Nrm = np.array([np.linalg.svd(C[list(tr)])[2][-1] for tr in tris])
    zeros = []
    for v in range(V):
        rho = unit((C[v] + C[(v + 1) % V])[None])[0]; B = perp_basis(rho)
        thr = np.abs(Nrm @ rho) < 1e-9
        G = Nrm[thr] @ B.T; G /= np.linalg.norm(G, axis=1)[:, None]
        probes = []
        pts = []
        for i, j in itertools.combinations(range(len(G)), 2):
            c = np.cross(G[i], G[j]); nc = np.linalg.norm(c)
            if nc > 1e-9: pts += [c / nc, -c / nc]
        pts = np.unique(np.round(np.array(pts), 8), axis=0)
        for p in pts:
            p = p / np.linalg.norm(p); thru = [g for g in G if abs(g @ p) < 1e-6]
            e1 = np.cross(p, thru[0]); e1 /= np.linalg.norm(e1); e2 = np.cross(p, e1)
            angs = []
            for g in thru:
                tg = np.cross(g, p); tg /= np.linalg.norm(tg); a = np.arctan2(tg @ e2, tg @ e1); angs += [a % (2 * np.pi), (a + np.pi) % (2 * np.pi)]
            angs = np.sort(np.array(angs)); mids = (angs + np.roll(angs, -1)) / 2; mids[-1] = (angs[-1] + angs[0] + 2 * np.pi) / 2
            for a in mids: probes.append(p + 1e-3 * (np.cos(a) * e1 + np.sin(a) * e2))
        probes = np.vstack([np.array(probes), np.random.default_rng(v).standard_normal((400, 3))]); probes /= np.linalg.norm(probes, axis=1)[:, None]
        U = unit(rho[None] + 1e-5 * (probes @ B))
        Nv, mg = Nprime(C, U, s, Minv)
        print(f'edge ({v},{(v+1)%V}): {len(G)} circles, min N\' = {Nv.min()} (min |lam| {mg:.1e})')
        if Nv.min() == 0: zeros.append(v)
    print('edges with N\' = 0 nearby:', zeros, ' (claimed: v = 6, 7, 16)')
    rng = np.random.default_rng(11); Ndir = []
    for _ in range(20):
        U = unit(rng.standard_normal((10000, 4))); Nv, mg = Nprime(C, U, s, Minv); Ndir.append(Nv)
    Ndir = np.concatenate(Ndir)
    print(f'random directions: zero share {100 * (Ndir == 0).mean():.2f}% of {len(Ndir)} (claimed 1.02%); N\' histogram (first values) {dict(zip(*[a.tolist() for a in np.unique(Ndir, return_counts=True)]))}')
