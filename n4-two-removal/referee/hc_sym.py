"""Rule 9, second method: maps with a cyclic symmetry.  C_{i+k} = R C_i, R = rot(2 pi p/n) (+) rot(2 pi q/n), n = V/k.
The rotation symmetry of C(V,4) then makes a_j periodic with period k, so only k inequalities a_j >= b+1 are needed.
k = 1: the finite family of 'torus polygons' is enumerated completely (all p,q).  k > 1: annealing over the k base vectors.
Every reported map is re-evaluated exactly (integers).   usage: hc_sym.py V k SECONDS OUT"""
import sys, json, time, math, itertools
import numpy as np
sys.path.insert(0, '/home/claude/referee')
from hc import Ev, exact_check

def make(V, k, p, q, base):
    n = V // k; C = np.zeros((V, 4))
    for m in range(n):
        a, b_ = 2 * np.pi * p * m / n, 2 * np.pi * q * m / n
        R = np.array([[np.cos(a), -np.sin(a), 0, 0], [np.sin(a), np.cos(a), 0, 0], [0, 0, np.cos(b_), -np.sin(b_)], [0, 0, np.sin(b_), np.cos(b_)]])
        for r in range(k):
            C[m * k + r] = R @ base[r]
    return C

if __name__ == '__main__':
    V = int(sys.argv[1]); k = int(sys.argv[2]); secs = float(sys.argv[3]); out = sys.argv[4]
    n = V // k; b = (V - 3) // 2; ev = Ev(V); rng = np.random.default_rng(1000 * V + k)
    best = None; tried = 0; generic = 0
    def consider(C, tag):
        global best
        try:
            d, a, m = ev(C)
        except np.linalg.LinAlgError:
            return None
        if not (m > 1e-7): return None
        if d < 0: a = -a; d = -d; C = C * np.array([-1, 1, 1, 1])
        val = (int(a.min()) - b, int((a > b).sum()))
        if best is None or val > best[0]: best = (val, C.copy(), tag)
        return d, a
    if k == 1:
        for p in range(0, n):
            for q in range(p, n):
                for half in (0, 1):      # half=1: twist C_i -> (-1)^i C_i when that is consistent (V even) or use angles (2p+1)pi/V style
                    tried += 1
                    base = [np.array([1.0, 0.0, 1.0, 0.0])]
                    C = make(V, 1, p, q, base)
                    if half:
                        if V % 2: continue
                        C = C * ((-1.0) ** np.arange(V))[:, None]
                    r = consider(C, dict(p=p, q=q, twist=half))
                    generic += r is not None
    else:
        t0 = time.time()
        pq = [(p, q) for p in range(n) for q in range(p, n) if (p, q) != (0, 0)]
        while time.time() - t0 < secs:
            p, q = pq[rng.integers(len(pq))]
            base = rng.normal(size=(k, 4))
            C = make(V, k, p, q, base); r = consider(C, dict(p=p, q=q)); tried += 1
            if r is None: continue
            generic += 1
            d, a = r; cur = np.minimum(a - b - 1, 0).sum() + 0.01 * np.minimum(a - b - 1, 1).sum()
            if d < 0: continue
            for it in range(1500):
                B2 = base.copy(); j = rng.integers(k)
                B2[j] = B2[j] + rng.normal(size=4) * 10 ** rng.uniform(-2.5, 0) if rng.random() > 0.05 else rng.normal(size=4)
                C2 = make(V, k, p, q, B2); r2 = consider(C2, dict(p=p, q=q)); tried += 1
                if r2 is None: continue
                d2, a2 = r2; s2 = np.minimum(a2 - b - 1, 0).sum() + 0.01 * np.minimum(a2 - b - 1, 1).sum()
                if s2 >= cur or rng.random() < math.exp((s2 - cur) / (0.25 * (1 - it / 1500) + 0.02)):
                    base, cur = B2, s2
                if time.time() - t0 > secs: break
    if best is None:
        print('V=%d b=%d symmetric k=%d: %d maps evaluated, none generic (all have a vanishing or tiny minor)' % (V, b, k, tried)); sys.exit()
    (val, Cb, tag) = best
    Ci, de, ce, ae = exact_check(Cb)
    rec = dict(V=V, b=b, k=k, tried=tried, generic=generic, tag=tag, deg=de, a=ae, min_a_minus_b=min(ae) - b, C=Ci)
    open(out, 'a').write(json.dumps(rec) + '\n')
    print("V=%d b=%d symmetric k=%d: %d maps evaluated (%d generic); best exact: min a_j - b = %d, deg %d, a = %s, %s" % (
        V, b, k, tried, generic, min(ae) - b, de, ae[:k] if k > 1 else ae[:1], tag), flush=True)
