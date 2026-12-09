# Write-up referee's own linking-number recount of the cold reviewer's best configurations.
# Own code only: own sink routine from the README definition; own lk via stereographic
# projection + exact segment-pair Gauss solid angles; calibrated on a Hopf pair.
import numpy as np, itertools

rng = np.random.default_rng(7)

def unit(v): return v / np.linalg.norm(v, axis=-1, keepdims=True)

def chi(*v): return int(np.sign(np.linalg.det(np.stack(v))))

def sink_sign(A0, Ai, Aj, J, K):
    cell = [Ai, Aj, J, K]; g = chi(*cell)
    if g == 0: return 0
    for a in range(4):
        rep = list(cell); rep[a] = A0
        if chi(*rep) != -g: return 0
    return g

def gain(A, J, K):
    n = len(A)
    return sum(sink_sign(A[0], A[i], A[i+1], J, K) for i in range(1, n-1))

def sink_sum(A, B):
    m = len(B)
    return sum(gain(A, B[q], B[(q+1) % m]) for q in range(m))

def geo_polyline(P, nseg):
    """closed geodesic polygon through rows of P (unit vectors), sampled nseg per arc"""
    pts = []
    m = len(P)
    for q in range(m):
        a, b = P[q], P[(q+1) % m]
        ang = np.arccos(np.clip(a @ b, -1, 1))
        for t in np.linspace(0, 1, nseg, endpoint=False):
            s = np.sin((1-t)*ang)*a + np.sin(t*ang)*b
            pts.append(s / np.linalg.norm(s))
    return np.array(pts)

def stereo(X, pole):
    M = np.column_stack([pole, rng.normal(size=(4,3))])
    Q, _ = np.linalg.qr(M)
    if Q[:,0] @ pole < 0: Q[:,0] *= -1
    if np.linalg.det(Q) < 0: Q[:,3] *= -1
    E = Q[:,1:]
    c = X @ pole
    return (X @ E) / (1 - c)[:, None]

def gauss_lk(PA3, PB3):
    """Gauss double sum over all segment pairs of two closed polylines in R^3 (exact per pair)."""
    def segs(P): return P, np.roll(P, -1, axis=0)
    a1, a2 = segs(PA3); b1, b2 = segs(PB3)
    total = 0.0
    # vectorised over B segments for each A segment
    for i in range(len(a1)):
        r13 = b1 - a1[i]; r14 = b2 - a1[i]; r23 = b1 - a2[i]; r24 = b2 - a2[i]
        n1 = np.cross(r13, r14); n2 = np.cross(r14, r24); n3 = np.cross(r24, r23); n4 = np.cross(r23, r13)
        def nz(v):
            nv = np.linalg.norm(v, axis=-1, keepdims=True); nv[nv == 0] = 1
            return v / nv
        n1, n2, n3, n4 = map(nz, (n1, n2, n3, n4))
        def asin_dot(u, v): return np.arcsin(np.clip((u*v).sum(-1), -1, 1))
        omega = asin_dot(n1,n2) + asin_dot(n2,n3) + asin_dot(n3,n4) + asin_dot(n4,n1)
        sign = np.sign(np.einsum('j,ij->i', a2[i]-a1[i], np.cross(b2-b1, a1[i]-b1)))
        total += (omega * sign).sum()
    return total / (4*np.pi)

def my_lk(A, B, nseg=60):
    """linking number of geodesic polygons A, B on S^3, two random poles for consistency"""
    PA = geo_polyline(A, nseg); PB = geo_polyline(B, nseg)
    out = []
    for _ in range(2):
        while True:
            pole = unit(rng.normal(size=4))
            d = np.concatenate([PA, PB]) @ pole
            if np.abs(1 - d).min() > 0.02: break
        out.append(gauss_lk(stereo(PA, pole), stereo(PB, pole)))
    return out

# --- calibration: Hopf pair, |lk| must be 1; and p,q winding -> pq ---
t8 = np.linspace(0, 2*np.pi, 8, endpoint=False)
A_h = np.column_stack([np.cos(t8), np.sin(t8), 0*t8, 0*t8])
B_h = np.column_stack([0*t8, 0*t8, np.cos(t8), np.sin(t8)])
print('Hopf calibration lk (expect +-1):', [round(x,3) for x in my_lk(A_h, B_h)])
t12 = np.linspace(0, 2*np.pi, 12, endpoint=False)
A2 = np.column_stack([np.cos(2*t12), np.sin(2*t12), 0*t12, 0*t12])  # winds twice
# perturb to avoid exact revisits
A2 = unit(A2 + 0.03*rng.normal(size=A2.shape))
B3 = np.column_stack([0*t12, 0*t12, np.cos(3*t12), np.sin(3*t12)])
B3 = unit(B3 + 0.03*rng.normal(size=B3.shape))
print('p=2,q=3 calibration lk (expect +-6):', [round(x,3) for x in my_lk(A2, B3, 80)])

# --- the reviewer's best configurations ---
import os
os.chdir('/home/claude/pkg/n4-pentagon-chain/referee')
print()
print(f"{'file':<16} {'S(sinks)':>9} {'my lk (2 poles)':>22} {'bound':>6}")
for n, tag, bound in ((8, 'lk8', lambda m: 2*m), (5, 'lk5', lambda m: m)):
    for m in range(3, 9):
        f = f'best_{tag}_m{m}.npy'
        X = np.load(f); A, B = unit(X[:n]), unit(X[n:])
        assert len(B) == m, (f, X.shape)
        S = sink_sum(A, B)
        lks = my_lk(A, B, 80)
        r = [round(x, 2) for x in lks]
        ok = all(abs(x - round(lks[0])) < 0.05 for x in lks)
        print(f'{f:<16} {S:>9} {str(r):>22} {bound(m):>6}  integer-consistent={ok}  |lk|<=bound: {abs(round(lks[0])) <= bound(m)}')

# --- windows: total gain of k+1 columns vs 2k+2 (no closed lk here, just the sink windows) ---
print()
for k in range(2, 9):
    X = np.load(f'best_win_k{k}.npy'); A, C = unit(X[:8]), unit(X[8:])
    tot = sum(gain(A, C[t], C[t+1]) for t in range(len(C)-1))
    print(f'best_win_k{k}: my window gain {tot} (claimed found {[5,6,7,8,10,9,12][k-2]}, bound {2*k+2})')
