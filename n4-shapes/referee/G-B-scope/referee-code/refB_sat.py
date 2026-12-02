"""Referee's own SAT encoder (refG_sat.Enc) applied to Theorem B's four-ordering sum
   4S = sum_j Q_j + 2 sum_z B_z   for K = {0..l-1}, Z far.
For each (V,l,k,Z): exact pattern maximum of the sum (binary search), compared with F (the proof's bound),
2h(V-2-h)+3 (what the theorem needs) and 4*floor(h(V-2-h)/2).  Also the per-piece maxima of L1, L1', L2, L3 and
the joint max Q_1 + Q_l + 2 sum B_z (coupling: should be <= separate maxima - 2k)."""
import sys, os, math, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from refG_sat import Enc
from pysat.solvers import Cadical153

def terms_B(e, K, Z):
    l = len(K); T = {}
    for j, y in enumerate(K):
        L = K[:j]; R = K[j + 1:]
        T[f'Q{j+1}'] = [(1,) + e.fan(y, N) for N in (L, R, L + Z, R + Z)]
    for i, z in enumerate(Z):
        after = Z[i + 1:]; rest = [u for u in K + Z if u != z and u not in after]
        T[f'B{z}'] = [(2,) + e.fan(z, after), (2,) + e.fan(z, rest)]
    return T

def maxsum(V, K, Z, which=None, lo=-400, hi=400):
    def sat(Kv):
        e = Enc(V); T = terms_B(e, K, Z)
        terms = []
        for k_, v in T.items():
            if which is None or k_ in which: terms += v
        e.atleast(terms, Kv)
        s = Cadical153(bootstrap_with=e.cl); r = s.solve(); s.delete(); return r
    a, b = lo, hi
    assert sat(a)
    while a < b:
        mid = (a + b + 1) // 2
        if sat(mid): a = mid
        else: b = mid - 1
    return a

def F_bound(V, l, k):
    n = V - 4; c = math.ceil((l - 2) / 2)
    Qe = 2 * c + 2 * (n - l + 2 - 2 * k) + 2 * k
    Qi = [(n + 1 - k - (max(0, l - j - 2) + max(0, j - 3))) if k >= 1 else 2 * math.ceil((n - (max(0, l - j - 2) + max(0, j - 3))) / 2) for j in range(2, l)]
    return 2 * Qe + sum(Qi) + 2 * k * (n + 1 - k) - 2 * k

def E_closed(V, l, k):
    n = V - 4; c = math.ceil((l - 2) / 2); return 4 * c + 3 * k * (l - 2) + l * l - (l - 2) * n - 6

if __name__ == '__main__':
    cases = []
    for V in [int(a) for a in sys.argv[1:]] or [9, 10, 11, 12, 13]:
        b = (V - 3) // 2
        for l in range(3, b + 2):
            for k in range(0, b + 2 - l):
                free = list(range(l + 2, V - 2))
                if k and len(free) < 2 * k - 1: continue
                Z = [free[round(i * (len(free) - 1) / max(1, k - 1))] for i in range(k)] if k > 1 else ([free[len(free) // 2]] if k == 1 else [])
                if any((a - c) % V in (1, V - 1) for a, c in itertools.combinations(Z, 2)): continue
                cases.append((V, l, k, Z))
    for V, l, k, Z in cases:
        K = list(range(l)); h = l + k; tgt = 2 * h * (V - 2 - h); F = F_bound(V, l, k); E = E_closed(V, l, k)
        mx = maxsum(V, K, Z)
        pieces = {}
        e = None
        for name in [f'Q{j}' for j in range(1, l + 1)] + [f'B{z}' for z in Z]:
            pieces[name] = maxsum(V, K, Z, which={name}, lo=-100, hi=200)
        sep = sum(pieces.values())
        joint_ends = maxsum(V, K, Z, which={'Q1', f'Q{l}'} | {f'B{z}' for z in Z}) if k else None
        sep_ends = pieces['Q1'] + pieces[f'Q{l}'] + sum(pieces[f'B{z}'] for z in Z)
        ok = mx <= F and (E > 3 or mx <= tgt + 3)
        print(f'V={V} l={l} k={k} Z={Z} h={h}: 4-sum max {mx} (S<= {mx//4}); F={F} (E={E}, Fd={F-tgt}); 2h(V-2-h)={tgt}, '
              f'target S<={h*(V-2-h)//2}; pieces {pieces} sum {sep}; ends+2B joint {joint_ends} vs separate {sep_ends} '
              f'(coupling loss {sep_ends - joint_ends if k else "-"}, needs >= {2*k}) {"OK" if ok else "FAIL"}', flush=True)
