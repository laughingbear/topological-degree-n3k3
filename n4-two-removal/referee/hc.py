"""Rule 9: attempt to break claim 3 for V = 14..20.  Float evaluation (numpy, batched), using the cyclic-order sign
rule s_G = sign det(C_i,C_i+1,C_k,C_k+1) that t01 verified exactly; every reported record is re-evaluated EXACTLY
(integers, ref_core) before it is printed as a result.
usage: hc.py V START SEED SECONDS OUT      START = cyc | cycdel | cycins | data:<file> | rand"""
import sys, json, time, math
import numpy as np
sys.path.insert(0, '/home/claude/referee')

def cyc_opt(V):
    i = np.arange(V); t = np.pi * i / V
    return ((-1.0) ** i)[:, None] * np.stack([np.cos(t), np.sin(t), np.cos(3 * t), np.sin(3 * t)], 1)

class Ev:
    def __init__(s, V):
        s.V = V
        quads = []; grp = []; view = []
        polys = [(list(range(V)), 0)]
        for j in range(V):
            cyc = [x for x in range(V) if x not in (j, (j + 1) % V)]
            polys.append((cyc, (j + V // 2) % V if (j + V // 2) % V not in (j, (j + 1) % V) else (j + 3) % V))
        for g, (cyc, v) in enumerate(polys):
            n = len(cyc)
            for a in range(n):
                for b in range(a + 2, n):
                    if (b + 1) % n == a: continue
                    q = (cyc[a], cyc[(a + 1) % n], cyc[b], cyc[(b + 1) % n])
                    if v in q: continue
                    quads.append(q); grp.append(g); view.append(v)
        s.q = np.array(quads); s.g = np.array(grp); s.v = np.array(view); s.ng = V + 1
    def __call__(s, C):
        G = C[s.q]                                   # (m,4,4) rows = vectors
        D = np.linalg.det(G)
        x = np.linalg.solve(np.transpose(G, (0, 2, 1)), -C[s.v][:, :, None])[:, :, 0]
        hit = (x > 0).all(1)
        margin = min(np.abs(x).min(), np.abs(D).min())
        degs = np.bincount(s.g, weights=np.sign(D) * hit, minlength=s.ng)
        d = int(round(degs[0])); a = d - np.round(degs[1:]).astype(int)
        return d, a, margin

def exact_check(C, scale=10**7):
    from ref_core import costs, all_minors_nonzero
    Ci = [tuple(int(round(x * scale)) for x in v) for v in C]
    assert all_minors_nonzero(Ci)
    d, c, a = costs(Ci)
    return Ci, d, c, a

def start(V, kind, rng):
    if kind == 'rand':
        return rng.normal(size=(V, 4))
    if kind == 'cyc':
        C = cyc_opt(V if V % 2 else V + 1)[:V] if V % 2 else None
        if C is None: kind = 'cycdel'
        else: return C
    if kind == 'cycdel':
        C = cyc_opt(V + 1 if (V + 1) % 2 else V + 2)
        while len(C) > V: C = np.delete(C, rng.integers(len(C)), 0)
        return C
    if kind == 'cycins' or kind.startswith('data:'):
        C = cyc_opt(V - 1 if (V - 1) % 2 else V - 2) if kind == 'cycins' else np.array(json.load(open(kind[5:])), float)
        C = C / np.linalg.norm(C, axis=1)[:, None]
        while len(C) < V:
            k = rng.integers(len(C))
            new = rng.normal(size=4)
            C = np.insert(C, k, new / np.linalg.norm(new), 0)
        return C
    raise ValueError(kind)

if __name__ == '__main__':
    V = int(sys.argv[1]); kind = sys.argv[2]; seed = int(sys.argv[3]); secs = float(sys.argv[4]); out = sys.argv[5]
    rng = np.random.default_rng(seed); ev = Ev(V); b = (V - 3) // 2
    C = start(V, kind, rng); C = C / np.linalg.norm(C, axis=1)[:, None]
    C = C + 1e-9 * rng.normal(size=C.shape)
    d, a, m = ev(C)
    if d < 0: C[:, 0] *= -1; d, a, m = ev(C)
    def score(d, a):         # lexicographic: deficiency below b+1, then how far below
        return (np.minimum(a - b - 1, 0).sum()) * 1.0 + 0.01 * np.minimum(a - b - 1, 1).sum()
    cur = score(d, a); best_min = a.min() - b; best = (C.copy(), d, a.copy()); it = 0; t0 = time.time(); T = 1.0
    best_score = cur; bestS = (C.copy(), d, a.copy())
    while time.time() - t0 < secs:
        it += 1
        T = max(0.02, 1.0 * (1 - (time.time() - t0) / secs)) if it % 50 == 0 else T
        C2 = C.copy(); k = rng.integers(V); r = rng.random()
        if r < 0.05:
            C2[k] = rng.normal(size=4)
        elif r < 0.15:           # move towards / mix with a neighbour or opposite of a vertex
            o = rng.integers(V); C2[k] = C2[k] + rng.normal() * 0.5 * C2[o]
        else:
            C2[k] = C2[k] + rng.normal(size=4) * 10 ** rng.uniform(-3, -0.3)
        C2[k] /= np.linalg.norm(C2[k])
        d2, a2, m2 = ev(C2)
        if d2 < 0 or m2 < 1e-9: continue
        s2 = score(d2, a2)
        if s2 >= cur or rng.random() < math.exp((s2 - cur) / (0.3 * T)):
            C, d, a, cur = C2, d2, a2, s2
            if a.min() - b > best_min:
                best_min = a.min() - b; best = (C.copy(), d, a.copy())
            if cur > best_score:
                best_score = cur; bestS = (C.copy(), d, a.copy())
    res = []
    for tag, (Cb, db, ab) in (('best_min', best), ('best_score', bestS)):
        Ci, de, ce, ae = exact_check(Cb)
        res.append(dict(V=V, b=b, start=kind, seed=seed, iters=it, tag=tag, deg=de, a=ae, min_a_minus_b=min(ae) - b,
                        n_pairs_above_b=sum(1 for x in ae if x > b), float_agrees=(de == db and list(ab) == ae), C=Ci))
    with open(out, 'a') as f:
        for r in res: f.write(json.dumps(r) + '\n')
    print("V=%d b=%d start=%s seed=%d iters=%d: exact best min a_j - b = %d (deg %d, a=%s); best-score map: %d of %d pairs > b, min-b=%d" % (
        V, b, kind, seed, it, res[0]['min_a_minus_b'], res[0]['deg'], res[0]['a'], res[1]['n_pairs_above_b'], V, res[1]['min_a_minus_b']), flush=True)
