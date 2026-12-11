"""P347 library: attack on R1* (x_v := fixP(v) - fixQ(v) <= k^2 at every vertex, odd V, k = (V-3)/2).
Conventions follow the referee's mylib (batch 3): facets {(a,a+1),(c,c+1)} stored (a,a+1,c,c+1 mod V), a<c;
s_t = sign det; u in cone(C_t) <=> u = sum lam_m C_m, all lam_m > 0.
x_v = sum over facets t not containing v with +C_v or -C_v in cone(C_t) of s_t  (= fixP - fixQ).
deg by Theorem L at three fixed generic directions (incoherent -> state rejected). Orientation: deg >= 0 (else x -> -x).
w_v (direct) = signed count of facets t containing v whose projected cone contains a generic delta in C_v^perp.
L1 (proved): x_v + w_v = 2 deg.
"""
import numpy as np, time

_FA = {}
def facets(V):
    if V not in _FA:
        out = []
        for a in range(V):
            for c in range(a + 2, V):
                if a == 0 and c == V - 1:
                    continue
                out.append((a, a + 1, c, (c + 1) % V))
        assert len(out) == V * (V - 3) // 2
        _FA[V] = np.array(out)
    return _FA[V]

def unit(C):
    C = np.asarray(C, float)
    return C / np.linalg.norm(C, axis=1)[:, None]

def thmC(V):
    x = np.pi * np.arange(V) / V
    return np.column_stack([np.cos(x), np.sin(x), np.cos(3 * x), np.sin(3 * x)]) * ((-1.0) ** np.arange(V))[:, None]

def D_of(V):
    b = (V - 3) // 2
    return b * (b + 1) // 2

_U = unit(np.random.default_rng(20261210).standard_normal((3, 4)))
_NOT = {}
def notin(V):
    if V not in _NOT:
        FA = facets(V)
        _NOT[V] = ~(FA[:, :, None] == np.arange(V)[None, None, :]).any(1)   # (F,V)
    return _NOT[V]

def evaluate(C, margin=1e-10):
    """(x, deg) with deg >= 0 orientation, or None if degenerate / incoherent."""
    V = len(C); FA = facets(V); M = C[FA]
    det = np.linalg.det(M)
    if np.abs(det).min() < 1e-12:
        return None
    s = np.sign(det)
    Minv = np.linalg.inv(np.transpose(M, (0, 2, 1)))
    L = np.einsum('fij,vj->fvi', Minv, C)                 # (F,V,4)
    NI = notin(V)
    if np.abs(L[NI]).min() < margin:
        return None
    LU = np.einsum('fij,nj->fni', Minv, _U)
    if np.abs(LU).min() < margin:
        return None
    dU = (s[:, None] * (LU > 0).all(2)).sum(0)
    if not (dU == dU[0]).all():
        return None
    fixed = NI & ((L > 0).all(2) | (L < 0).all(2))
    x = (fixed * s[:, None]).sum(0).astype(int)
    d = int(dU[0])
    if d < 0:
        x = -x; d = -d
    return x, d

def link_counts(C, seed=0):
    """direct w_v for all v, in the deg >= 0 orientation."""
    rng = np.random.default_rng(seed)
    V = len(C); FA = facets(V); s = np.sign(np.linalg.det(C[FA]))
    sgn = 1 if int((s[:, None] * (np.einsum('fij,nj->fni', np.linalg.inv(np.transpose(C[FA], (0, 2, 1))), _U) > 0).all(2)).sum(0)[0]) >= 0 else -1
    out = []
    for v in range(V):
        u = C[v]; B = np.linalg.svd(u[None])[2][1:]
        dl = unit(rng.standard_normal((1, 3)))[0] @ B
        tot = 0
        for t, st in zip(FA, s):
            if v not in t:
                continue
            o = [m for m in t if m != v]
            P = C[o] - np.outer(C[o] @ u, u)
            lam = np.linalg.lstsq(P.T, dl, rcond=None)[0]
            if (lam > 0).all():
                tot += int(st)
        out.append(sgn * tot)
    return np.array(out)

def anneal(V, mode, start, seconds, seed, start_map=None):
    """mode: near1 (deg >= D-1), atD (deg = D), atDsum (deg = D, objective sum x), free (no constraint).
    Records statistics over EVERY valid evaluated state (not only accepted ones)."""
    rng = np.random.default_rng(seed); k = (V - 3) // 2; D = D_of(V); K2 = k * k
    ok = {'near1': lambda d: d >= D - 1, 'atD': lambda d: d == D,
          'atDsum': lambda d: d == D, 'free': lambda d: True}[mode]
    def obj(x):
        m = np.sort(x)[::-1]
        if mode == 'atDsum':
            return float(x.sum() + 0.1 * m[0])
        return float(m[0] + 0.1 * m[1] + 0.01 * x.sum())
    if start == 'thmc':
        C = unit(thmC(V) @ np.linalg.qr(rng.standard_normal((4, 4)))[0])
        C = unit(C + 1e-3 * rng.standard_normal(C.shape))
    elif start == 'random':
        C = unit(rng.standard_normal((V, 4)))
    else:
        C = unit(start_map)
    ev = evaluate(C)
    while ev is None:
        C = unit(C + 1e-4 * rng.standard_normal(C.shape)); ev = evaluate(C)
    st = dict(V=V, mode=mode, start=start, seed=seed, nevals=0, nvalid=0, n_atD=0, n_ok=0,
              max_excess=-10**9, max_excess_deg=None, bylevel={}, wmin_hist_atD={}, climb_s=None,
              best_obj=None, best_deg=None, best_x=None)
    viol = []; best_ex = (-10**9, None, None)
    def record(x, d, C):
        nonlocal best_ex
        st['nvalid'] += 1
        mx = int(x.max()); ex = mx - K2
        st['bylevel'][d] = max(st['bylevel'].get(d, -10**9), mx)
        if d == D:
            st['n_atD'] += 1
            wm = 2 * D - mx
            st['wmin_hist_atD'][wm] = st['wmin_hist_atD'].get(wm, 0) + 1
        if ex > st['max_excess'] or (ex == st['max_excess'] and st['max_excess_deg'] is not None and d > st['max_excess_deg']):
            st['max_excess'] = ex; st['max_excess_deg'] = d
        if ex > best_ex[0]:
            best_ex = (ex, C.copy(), d)
        if ex > 0 and len(viol) < 5:
            viol.append(C.copy())
    x, d = ev; record(x, d, C)
    phase = 'anneal' if ok(d) else 'climb'
    if phase == 'anneal':
        st['climb_s'] = 0.0
    cur = (C, x, d, obj(x) if ok(d) else 10.0 * d + 0.1 * x.max())
    best = None
    t0 = time.time()
    while True:
        el = time.time() - t0
        if el > seconds:
            break
        frac = el / seconds
        T = 1.0 * (1 - frac) + 0.05; sig = 0.3 * (1 - frac) + 0.02
        C2 = cur[0].copy(); n = int(rng.integers(1, 3)); vs = rng.choice(V, n, replace=False)
        C2[vs] += sig * rng.standard_normal((n, 4)); C2 = unit(C2)
        st['nevals'] += 1
        ev2 = evaluate(C2)
        if ev2 is None:
            continue
        x2, d2 = ev2
        record(x2, d2, C2)
        if phase == 'climb':
            o2 = 10.0 * d2 + 0.1 * x2.max()
            if ok(d2):
                phase = 'anneal'; st['climb_s'] = round(el, 1)
                cur = (C2, x2, d2, obj(x2))
                continue
            if o2 >= cur[3] or rng.random() < np.exp((o2 - cur[3]) / T):
                cur = (C2, x2, d2, o2)
            continue
        if not ok(d2):
            continue
        st['n_ok'] += 1
        o2 = obj(x2)
        if o2 >= cur[3] or rng.random() < np.exp((o2 - cur[3]) / T):
            cur = (C2, x2, d2, o2)
            if best is None or o2 > best[0]:
                best = (o2, C2.copy(), x2.copy(), d2)
    if best is not None:
        st['best_obj'] = round(best[0], 3); st['best_deg'] = best[3]; st['best_x'] = best[2].tolist()
    st['bylevel'] = {int(a): int(b) for a, b in sorted(st['bylevel'].items())}
    st['wmin_hist_atD'] = {int(a): int(b) for a, b in sorted(st['wmin_hist_atD'].items())}
    return st, best_ex[1], best_ex[2], (best[1] if best is not None else None), viol
