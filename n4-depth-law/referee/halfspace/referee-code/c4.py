# Referee's independent search for the maximum |winding number| of the projected polygon over all 2-planes (Claim C4).
# (a) uniform random planes, (b) own enumeration of common transversals of 4 edge lines with many perturbations at
# several scales, (c) plateau random walks from the best planes found.  Float arithmetic (winding numbers are integers).
import sys, json, itertools, collections
import numpy as np
sys.path.insert(0, '/home/claude/ref')
D = sys.argv[1]; NR = int(sys.argv[2]) if len(sys.argv) > 2 else 2_000_000
rng = np.random.default_rng(424242)

def wind(C, A):
    """A: (n,2,4) covector frames; returns integer winding numbers of the polygons (A C_i)_i about 0, and a margin."""
    X = np.einsum('nkj,ij->nik', A, C)
    ang = np.arctan2(X[..., 1], X[..., 0])
    d = np.diff(np.concatenate([ang, ang[:, :1]], axis=1), axis=1)
    d = (d + np.pi) % (2 * np.pi) - np.pi
    return np.rint(d.sum(1) / (2 * np.pi)).astype(int), np.pi - np.abs(d).max(1)

def klein(p, q):  # p01 q23 - p02 q13 + p03 q12 + p23 q01 - p13 q02 + p12 q03 ; order 01,02,03,12,13,23
    return p[0]*q[5] - p[1]*q[4] + p[2]*q[3] + p[5]*q[0] - p[4]*q[1] + p[3]*q[2]

def pl(a, b):
    return np.array([a[i]*b[j] - a[j]*b[i] for i in range(4) for j in range(i + 1, 4)])

def transversals(lines):
    """Planes (as 2x4 covector frames with that kernel) meeting the four given 2-planes non-trivially."""
    # linear conditions klein(x, l_k) = 0 : coefficient vector is l_k with the Klein dual applied
    dual = lambda l: np.array([l[5], -l[4], l[3], l[2], -l[1], l[0]])
    A = np.array([dual(l) for l in lines])
    _, sv, vt = np.linalg.svd(A)
    n1, n2 = vt[4], vt[5]
    # find (x,y) with klein(x n1 + y n2, same) = 0
    a = klein(n1, n1); b = 2 * klein(n1, n2); c = klein(n2, n2)
    sols = []
    if abs(a) < 1e-14 and abs(c) < 1e-14:
        sols = [n1, n2]
    elif abs(a) >= abs(c):
        disc = b*b - 4*a*c
        if disc < 0: return []
        r = np.sqrt(disc); sols = [((-b + r) / (2*a)) * n1 + n2, ((-b - r) / (2*a)) * n1 + n2]
    else:
        disc = b*b - 4*a*c
        if disc < 0: return []
        r = np.sqrt(disc); sols = [n1 + ((-b + r) / (2*c)) * n2, n1 + ((-b - r) / (2*c)) * n2]
    out = []
    for p in sols:
        P = np.zeros((4, 4)); k = 0
        for i in range(4):
            for j in range(i + 1, 4):
                P[i, j] = p[k]; P[j, i] = -p[k]; k += 1
        # P = a^b ; its column space is the plane L ; covectors annihilating L = left null space
        u, s, vt2 = np.linalg.svd(P)
        if s[2] > 1e-6 * s[0]: continue
        out.append(u[:, 2:].T)
    return out

maps = {k: np.array(v, float) for k, v in json.load(open(D + '/conjF_counterexamples.json')).items()}
degs = {'F_counter_V9': 3, 'F_counter_V10': 3, 'F_counter_V11': 3, 'F_counter_V12': 6, 'F_counter_V13': 7, 'F_counter_V14': 6}  # from test_basic (exact)
for name, C in maps.items():
    C = C / np.linalg.norm(C, axis=1)[:, None]; V = len(C); d = degs[name]
    hist = collections.Counter(); best = {}
    def record(A):
        m, mar = wind(C, A)
        ok = mar > 1e-9
        for v in np.unique(np.abs(m[ok])):
            hist[int(v)] += int((np.abs(m[ok]) == v).sum())
            if int(v) not in best: best[int(v)] = A[ok][np.abs(m[ok]) == v][:50]
        return m
    # (a) random planes
    for _ in range(NR // 200000):
        record(rng.standard_normal((200000, 2, 4)))
    ha = dict(sorted(hist.items()))
    # (b) transversals
    L = [pl(C[i], C[(i + 1) % V]) for i in range(V)]
    T = []
    for S in itertools.combinations(range(V), 4): T += transversals([L[i] for i in S])
    T = np.array(T); nt = len(T)
    for eps in (3e-2, 1e-2, 3e-3, 1e-3, 1e-4, 1e-5):
        for rep in range(4):
            record((T[:, None] + eps * rng.standard_normal((nt, 60, 2, 4))).reshape(-1, 2, 4))
    hb = dict(sorted(hist.items()))
    # (c) plateau walks from the top value
    top = max(best); cur = best[top][:20].copy(); found = top
    for step in range(3000):
        prop = cur + 10 ** rng.uniform(-3, -0.5) * rng.standard_normal(cur.shape)
        m, mar = wind(C, prop); acc = (np.abs(m) >= found) & (mar > 1e-9)
        if (np.abs(m)[acc] > found).any():
            found = int(np.abs(m)[acc].max()); cur = np.repeat(prop[np.abs(m) == found][:1], 20, 0); continue
        cur[acc] = prop[acc]
    print(f"{name}: V {V} deg {d} need p*q >= {2*d} | random planes |wind| histogram {ha} | after transversal probes "
          f"({nt} transversals x 1440 probes) {hb} | plateau walk max {found} | max|wind|^2 = {max(max(hb), found)**2} "
          f"{'< 2deg: C4 example stands' if max(max(hb), found)**2 < 2*d else '>= 2deg: NEEDS PAIR CHECK'}", flush=True)
