"""P348/P349 extensions of p347lib.
evaluate_full(C) -> (x, deg, q, fx) in the deg >= 0 orientation:
  x_v  = fixP(v) - fixQ(v); q = # facets with sign opposite to deg;
  fx_v = sum_e (W_e^{fix,+}(v) - h)^+, W_e^{fix,+}(v) = # positive facets t in row e, v not in t, +-C_v in cone(C_t); h = ceil((V-3)/2).
anneal_fx: (V1'') threshold attack, hard constraint deg >= D-(k-1), surrogate S = sum_v (TH - fx_v)^+ - 1e-3 sum fx.
anneal_qtop: reach deg = D with q >= 1 (hard q >= 1), objective 10 deg + max_v x_v; records every deg = D, q >= 1 state.
"""
import numpy as np, time, os
from p347lib import facets, unit, thmC, D_of, notin, _U, anneal

def evaluate_full(C, margin=1e-10):
    V = len(C); FA = facets(V); M = C[FA]
    det = np.linalg.det(M)
    if np.abs(det).min() < 1e-12:
        return None
    s = np.sign(det)
    Minv = np.linalg.inv(np.transpose(M, (0, 2, 1)))
    L = np.einsum('fij,vj->fvi', Minv, C)
    NI = notin(V)
    if np.abs(L[NI]).min() < margin:
        return None
    LU = np.einsum('fij,nj->fni', Minv, _U)
    if np.abs(LU).min() < margin:
        return None
    dU = (s[:, None] * (LU > 0).all(2)).sum(0)
    if not (dU == dU[0]).all():
        return None
    d = int(dU[0]); sg = 1 if d >= 0 else -1
    so = s * sg
    fixed = NI & ((L > 0).all(2) | (L < 0).all(2))
    x = (fixed * so[:, None]).sum(0).astype(int)
    okP = (fixed & (so > 0)[:, None]).astype(int)
    WP = np.zeros((V, V), int)
    np.add.at(WP, FA[:, 0], okP); np.add.at(WP, FA[:, 2], okP)
    h = (V - 3 + 1) // 2
    fx = np.maximum(WP - h, 0).sum(0)
    q = int((so < 0).sum())
    return x, abs(d), q, fx

def _start(V, start, rng, start_map):
    if start == 'thmc':
        C = unit(thmC(V) @ np.linalg.qr(rng.standard_normal((4, 4)))[0]); return unit(C + 1e-3 * rng.standard_normal(C.shape))
    if start == 'random':
        return unit(rng.standard_normal((V, 4)))
    return unit(start_map)

def anneal_fx(V, TH, start, seconds, seed, start_map=None):
    rng = np.random.default_rng(seed); k = (V - 3) // 2; D = D_of(V); dmin = D - (k - 1)
    C = _start(V, start, rng, start_map); ev = evaluate_full(C)
    while ev is None:
        C = unit(C + 1e-4 * rng.standard_normal(C.shape)); ev = evaluate_full(C)
    S = lambda fx: float(np.maximum(TH - fx, 0).sum() - 1e-3 * fx.sum())
    st = dict(V=V, TH=TH, start=start, seed=seed, nevals=0, nvalid=0, n_ok=0, n_hit=0, climb_s=None,
              best_minfx=-1, best_fx=None, best_deg=None, best_q=None, best_S=None)
    x, d, q, fx = ev
    phase = 'anneal' if d >= dmin else 'climb'
    if phase == 'anneal': st['climb_s'] = 0.0
    cur = (C, d, fx, S(fx) if phase == 'anneal' else -10.0 * d + 0.01 * S(fx))
    best = None; hits = []; t0 = time.time()
    while True:
        el = time.time() - t0
        if el > seconds: break
        frac = el / seconds; T = 0.6 * (1 - frac) + 0.02; sig = 0.3 * (1 - frac) + 0.02
        C2 = cur[0].copy(); n = int(rng.integers(1, 3)); vs = rng.choice(V, n, replace=False)
        C2[vs] += sig * rng.standard_normal((n, 4)); C2 = unit(C2)
        st['nevals'] += 1
        ev2 = evaluate_full(C2)
        if ev2 is None: continue
        x2, d2, q2, fx2 = ev2; st['nvalid'] += 1
        if phase == 'climb':
            o2 = -10.0 * d2 + 0.01 * S(fx2)
            if d2 >= dmin:
                phase = 'anneal'; st['climb_s'] = round(el, 1); cur = (C2, d2, fx2, S(fx2)); continue
            if o2 <= cur[3] or rng.random() < np.exp((cur[3] - o2) / T): cur = (C2, d2, fx2, o2)
            continue
        if d2 < dmin: continue
        st['n_ok'] += 1
        if fx2.min() >= TH:
            st['n_hit'] += 1
            if len(hits) < 3: hits.append(C2.copy())
        s2 = S(fx2)
        if s2 <= cur[3] or rng.random() < np.exp((cur[3] - s2) / T):
            cur = (C2, d2, fx2, s2)
            key = (int(fx2.min()), -s2)
            if best is None or key > best[0]:
                best = (key, C2.copy(), fx2.copy(), d2, q2, s2)
    if best is not None:
        st.update(best_minfx=int(best[2].min()), best_fx=best[2].tolist(), best_deg=best[3], best_q=best[4], best_S=round(best[5], 3))
    return st, (best[1] if best is not None else None), hits

def anneal_qtop(V, seconds, seed):
    rng = np.random.default_rng(seed); k = (V - 3) // 2; D = D_of(V); K2 = k * k
    C = unit(thmC(V) @ np.linalg.qr(rng.standard_normal((4, 4)))[0]); C = unit(C + 1e-3 * rng.standard_normal(C.shape))
    ev = evaluate_full(C)
    t0 = time.time()
    while ev is None or not (ev[1] == D - 1 and ev[2] >= 1):          # descend to a mixed-sign deg = D-1 state
        C2 = unit(C + 0.2 * rng.standard_normal(C.shape) * (rng.random((V, 1)) < 0.2)); e2 = evaluate_full(C2)
        if e2 is not None and D - 1 <= e2[1] <= D: C, ev = C2, e2
        if time.time() - t0 > seconds / 3: break
    st = dict(V=V, seed=seed, start_deg=ev[1] if ev else None, start_q=ev[2] if ev else None, nevals=0, n_valid_q=0,
              n_topmixed=0, topmixed_q={}, topmixed_maxx=None, max_excess=-10**9, bylevel_q1={}, max_deg_q1=-1)
    obj = lambda e: 10.0 * e[1] + e[0].max()
    cur = (C, ev, obj(ev)); keep = []
    t0 = time.time()
    while True:
        el = time.time() - t0
        if el > seconds: break
        frac = el / seconds; T = 2.0 * (1 - frac) + 0.1; sig = 0.3 * (1 - frac) + 0.02
        C2 = cur[0].copy(); n = int(rng.integers(1, 3)); vs = rng.choice(V, n, replace=False)
        C2[vs] += sig * rng.standard_normal((n, 4)); C2 = unit(C2)
        st['nevals'] += 1
        e2 = evaluate_full(C2)
        if e2 is None or e2[2] < 1: continue
        x2, d2, q2, fx2 = e2; st['n_valid_q'] += 1
        mx = int(x2.max()); st['max_excess'] = max(st['max_excess'], mx - K2); st['max_deg_q1'] = max(st['max_deg_q1'], d2)
        st['bylevel_q1'][d2] = max(st['bylevel_q1'].get(d2, -99), mx)
        if d2 >= D:
            st['n_topmixed'] += 1; st['topmixed_q'][q2] = st['topmixed_q'].get(q2, 0) + 1
            st['topmixed_maxx'] = mx if st['topmixed_maxx'] is None else max(st['topmixed_maxx'], mx)
            if len(keep) < 3: keep.append(C2.copy())
        o2 = obj(e2)
        if o2 >= cur[2] or rng.random() < np.exp((o2 - cur[2]) / T): cur = (C2, e2, o2)
    st['bylevel_q1'] = {int(a): int(b) for a, b in sorted(st['bylevel_q1'].items())}
    st['topmixed_q'] = {int(a): int(b) for a, b in sorted(st['topmixed_q'].items())}
    return st, keep

def work(job):
    kind, OUT = job[0], job[-1]
    if kind == 'fx':
        _, V, TH, start, sec, seed, sm, _ = job
        st, Cb, hits = anneal_fx(V, TH, start, sec, seed, sm)
        tag = f"fx_V{V}_th{TH}_{start}_s{seed}"
        if Cb is not None: np.save(os.path.join(OUT, f"best_{tag}.npy"), Cb)
        for i, C in enumerate(hits): np.save(os.path.join(OUT, f"HIT_{tag}_{i}.npy"), C)
        return st
    if kind == 'r1':
        _, V, mode, start, sec, seed, sm, _ = job
        st, Cex, dex, Cb, viol = anneal(V, mode, start, sec, seed, sm)
        tag = f"r1_V{V}_{mode}_{start}_s{seed}"
        if Cex is not None: np.save(os.path.join(OUT, f"maxex_{tag}.npy"), Cex)
        for i, C in enumerate(viol): np.save(os.path.join(OUT, f"VIOL_{tag}_{i}.npy"), C)
        st['nviol_saved'] = len(viol); return st
    if kind == 'qtop':
        _, V, sec, seed, _ = job
        st, keep = anneal_qtop(V, sec, seed)
        for i, C in enumerate(keep): np.save(os.path.join(OUT, f"TOPMIXED_V{V}_s{seed}_{i}.npy"), C)
        return st
