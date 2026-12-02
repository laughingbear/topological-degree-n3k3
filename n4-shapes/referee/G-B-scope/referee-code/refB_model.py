"""Referee: brute force of the slot model for the lemmas of Theorem B (no SAT, no pat.py).
For a fan of y the signs p_s, q_s (s = y+2..y-3) and tau_k (k = y+2..y-2) of the untwisted map C are independent +-1
variables; in C^(N) they twist by Lemma M's rules; slot covers iff p = q = tau_{s+1} = -tau_s (twisted) and
contributes twisted p.  For each (V, l, k, Z) and each piece we compute the exact maximum over all assignments
and compare with the lemma's bound, with the equality indicator e (L1/L1') or d (L3) read off the assignment.
Also checks the (b') covering condition of L1' (CLAIMS says p = q = -tau'_s; referee derives p = tau'_{s+1}, q = -tau'_s).
"""
import itertools, sys, math
import numpy as np

def fan_total(V, y, maps, bits_iter, slots, tks, hook=None):
    """maps: list of (N:set). Returns dict of (e-key)->max total, where e-key is given by hook(p,q,tau) (or ())."""
    best = {}
    for bits in bits_iter:
        nP = len(slots)
        p = dict(zip(slots, bits[:nP])); q = dict(zip(slots, bits[nP:2 * nP])); tau = dict(zip(tks, bits[2 * nP:]))
        tot = 0
        for N in maps:
            e = lambda k: -1 if (k % V) in N else 1
            ea = e(y - 1); ed = e(y + 1)
            for s in slots:
                s1 = (s + 1) % V
                ps = p[s] * ea * e(s) * e(s1); qs = q[s] * ed * e(s) * e(s1)
                ts = tau[s] * ea * ed * e(s); ts1 = tau[s1] * ea * ed * e(s1)
                if ps == qs == ts1 == -ts:
                    tot += ps
        key = hook(p, q, tau) if hook else ()
        if key not in best or tot > best[key]: best[key] = tot
    return best

def vec_fan_total(V, y, maps, slots, tks, hook_cols):
    """numpy version: enumerate all 2^(3n+1) assignments in blocks."""
    nP = len(slots); nT = len(tks); nb = 2 * nP + nT
    N_ = 1 << nb
    idx = {('p', s): i for i, s in enumerate(slots)}
    idx.update({('q', s): nP + i for i, s in enumerate(slots)})
    idx.update({('t', k): 2 * nP + i for i, k in enumerate(tks)})
    best = {}
    B = 1 << 20
    for start in range(0, N_, B):
        a = np.arange(start, min(N_, start + B), dtype=np.int64)
        bit = lambda i: 1 - 2 * ((a >> i) & 1)
        tot = np.zeros(len(a), dtype=np.int64)
        for N in maps:
            e = lambda k: -1 if (k % V) in N else 1
            ea = e(y - 1); ed = e(y + 1)
            for s in slots:
                s1 = (s + 1) % V
                ps = bit(idx[('p', s)]) * (ea * e(s) * e(s1)); qs = bit(idx[('q', s)]) * (ed * e(s) * e(s1))
                ts = bit(idx[('t', s)]) * (ea * ed * e(s)); ts1 = bit(idx[('t', s1)]) * (ea * ed * e(s1))
                cov = (ps == qs) & (qs == ts1) & (ts1 == -ts)
                tot += np.where(cov, ps, 0)
        key = np.zeros(len(a), dtype=np.int64)
        for c, (kind, s) in enumerate(hook_cols):
            key += ((bit(idx[(kind, s)]) + 1) // 2) << c
        for kv in np.unique(key):
            m = tot[key == kv].max()
            if kv not in best or m > best[kv]: best[int(kv)] = int(m)
    return best

def check_case(V, l, k, Z):
    n = V - 4; K = list(range(l)); U = K + Z; res = []
    c = math.ceil((l - 2) / 2); base_end = 2 * c + 2 * (n - l + 2 - 2 * k) + 2 * k
    for y in range(l):
        L = K[:y]; R = K[y + 1:]
        maps = [set(L), set(R), set(L) | set(Z), set(R) | set(Z)]
        slots = [(y + i) % V for i in range(2, V - 2)]; tks = [(y + i) % V for i in range(2, V - 1)]
        j = y + 1
        if j == 1:
            # e_1: #z with q_{z-1} == q_z  (q = sigma^1), key bits = q_{z-1}, q_z per z
            cols = []
            for z in Z: cols += [('q', (z - 1) % V), ('q', z % V)]
            best = vec_fan_total(V, y, maps, slots, tks, cols)
            worst = {}
            for kv, m in best.items():
                e1 = sum(1 for i in range(k) if ((kv >> (2 * i)) & 1) == ((kv >> (2 * i + 1)) & 1))
                worst[e1] = max(worst.get(e1, -99), m)
            for e1, m in sorted(worst.items()):
                res.append((f'V={V} l={l} Z={Z} L1  Q1 e1={e1}: max {m} bound {base_end - e1}', m <= base_end - e1, m == base_end - e1))
        elif j == l:
            cols = []
            for z in Z: cols += [('p', (z - 1) % V), ('p', z % V)]   # p = sigma^{l-1}
            best = vec_fan_total(V, y, maps, slots, tks, cols)
            worst = {}
            for kv, m in best.items():
                e = sum(1 for i in range(k) if ((kv >> (2 * i)) & 1) == ((kv >> (2 * i + 1)) & 1))
                worst[e] = max(worst.get(e, -99), m)
            for e, m in sorted(worst.items()):
                res.append((f"V={V} l={l} Z={Z} L1' Q{l} e={e}: max {m} bound {base_end - e}", m <= base_end - e, m == base_end - e))
        else:
            inner = max(0, l - j - 2) + max(0, j - 3)
            bnd = (n + 1 - k - inner) if k >= 1 else 2 * math.ceil((n - inner) / 2)
            best = vec_fan_total(V, y, maps, slots, tks, [])
            m = best[0]
            res.append((f'V={V} l={l} Z={Z} L2  Q{j}: max {m} bound {bnd}', m <= bnd, m == bnd))
    # L3: fan of z, maps M = C^(after), M^(X)
    for i, z in enumerate(Z):
        after = set(Z[i + 1:]); X = set(U) - {z}
        maps = [after, (after ^ X)]   # negate X on top of M: symmetric difference
        slots = [(z + i_) % V for i_ in range(2, V - 2)]; tks = [(z + i_) % V for i_ in range(2, V - 1)]
        # d_z: block edges (y_i,y_{i+1}) with p != q at slot y_i, in the first map M (same in both maps)
        cols = []
        for e_ in range(l - 1): cols += [('p', e_), ('q', e_)]
        # p,q of the fan of z in M: twisted from C by 'after' -- the key must use the twisted values; block edges are
        # far from 'after' vertices? not necessarily (other z's are not in the block slot) -> p twist by eps_{z-1} eps_s eps_{s+1} = 1 for block slots since z-1, y_i, y_{i+1} not in 'after'. OK.
        best = vec_fan_total(V, z, maps, slots, tks, cols)
        worst = {}
        for kv, m in best.items():
            d = sum(1 for e_ in range(l - 1) if ((kv >> (2 * e_)) & 1) != ((kv >> (2 * e_ + 1)) & 1))
            worst[d] = max(worst.get(d, -99), m)
        for d, m in sorted(worst.items()):
            res.append((f'V={V} l={l} Z={Z} L3  B{z} d={d}: max {m} bound {V - 3 - k - d}', m <= V - 3 - k - d, m == V - 3 - k - d))
    return res

def check_bprime(V, l):
    """L1' slot (b') = (y_0, y_1) in the fan of y_l: which covering condition is right?  Count, over all assignments,
    agreement of the slot's total (over the 2 maps per c; Z empty) with  2 tau'_{y1} [p = tau'_{y1}, q = -tau'_{y0}]  vs
    CLAIMS'  2 tau'_{y1} [p = q = -tau'_{y0}]."""
    y = l - 1; K = list(range(l)); L = set(K[:y])
    maps = [set(), L]
    slots = [(y + i) % V for i in range(2, V - 2)]; tks = [(y + i) % V for i in range(2, V - 1)]
    s0 = (-1) % V; s1 = 0
    agree_ref = agree_claims = total = 0
    nP = len(slots); nT = len(tks)
    for bits in itertools.product((1, -1), repeat=2 * nP + nT):
        p = dict(zip(slots, bits[:nP])); q = dict(zip(slots, bits[nP:2 * nP])); tau = dict(zip(tks, bits[2 * nP:]))
        tot = 0
        for N in maps:
            e = lambda kk: -1 if (kk % V) in N else 1
            ea = e(y - 1); ed = e(y + 1)
            ps = p[s0] * ea * e(s0) * e(s1); qs = q[s0] * ed * e(s0) * e(s1)
            ts = tau[s0] * ea * ed * e(s0); ts1 = tau[s1] * ea * ed * e(s1)
            if ps == qs == ts1 == -ts: tot += ps
        tot *= 2  # both c
        ref = 2 * tau[s1] * int(p[s0] == tau[s1] and q[s0] == -tau[s0])
        cla = 2 * tau[s1] * int(p[s0] == q[s0] == -tau[s0])
        total += 1; agree_ref += tot == ref; agree_claims += tot == cla
    print(f"(b') check V={V} l={l}: assignments {total}; referee formula agrees {agree_ref}; CLAIMS formula agrees {agree_claims}")

if __name__ == '__main__':
    check_bprime(7, 3); check_bprime(8, 3); check_bprime(8, 4)
    cases = [(9, 3, 0, []), (9, 3, 1, [5]), (9, 4, 0, []), (9, 3, 2, [5, 7]) if False else (9, 4, 1, [6]),
             (11, 3, 1, [6]), (11, 3, 2, [5, 8]), (11, 4, 1, [7]), (11, 5, 0, []), (11, 4, 0, []), (11, 3, 0, [])]
    allok = True
    for V, l, k, Z in cases:
        for r in check_case(V, l, k, Z):
            print(r[0], 'OK' if r[1] else 'VIOLATED', 'attained' if r[2] else '', flush=True)
            allok &= r[1]
    print('ALL OK' if allok else 'SOME FAIL')
