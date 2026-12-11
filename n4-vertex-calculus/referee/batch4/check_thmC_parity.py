"""Item 4 (P2): Theorem C's crossing set at every vertex = the even-index-distance pairs, all s = +1.
Numerical confirmation of the two ingredients of the proof (see report):
  (A) C_i = Phi(i*theta), Phi(s) = (cos s, sin s, cos 3s, sin 3s), theta = pi (V+1)/V;
  (B) sign det(Phi(s_1),..,Phi(s_4)) = c * prod_{l<m} sign sin(s_m - s_l), c a universal constant;
  (C) for the 5 points 0, a, a+1, c, c+1 the Cramer coefficient signs are (-1)^{a+1},(-1)^{a+1},(-1)^{c+1},(-1)^{c+1},
      so +-C_0 in cone <=> c - a even.
Then the full statement is checked by brute force for V = 7..31 at every vertex."""
import sys, itertools, numpy as np
sys.path.insert(0, '/home/claude/ref')
from ref4lib import *

def Phi(s):
    return np.array([np.cos(s), np.sin(s), np.cos(3 * s), np.sin(3 * s)])

rng = np.random.default_rng(1)
# (A)
for V in (7, 9, 11, 13, 17, 25):
    th = np.pi * (V + 1) / V
    C = thmC(V); C2 = unit(np.array([Phi(i * th) for i in range(V)]))
    assert np.allclose(C, C2), V
print('(A) C_i = Phi(i*pi*(V+1)/V) holds (V = 7..25).')
# (B)
cs = set()
for _ in range(20000):
    s = rng.uniform(0, 2 * np.pi, 4)
    d = np.linalg.det([Phi(x) for x in s])
    p = np.prod([np.sign(np.sin(s[m] - s[l])) for l in range(4) for m in range(l + 1, 4)])
    cs.add(int(np.sign(d) * p))
print('(B) sign det / prod sign sin over 20000 random 4-tuples takes the values', cs, '(a single constant => formula holds)')
# magnitude check of (B): det = c * prod sin(s_m - s_l)
s = rng.uniform(0, 2 * np.pi, 4); d = np.linalg.det([Phi(x) for x in s]); p = np.prod([np.sin(s[m] - s[l]) for l in range(4) for m in range(l + 1, 4)])
s2 = rng.uniform(0, 2 * np.pi, 4); d2 = np.linalg.det([Phi(x) for x in s2]); p2 = np.prod([np.sin(s2[m] - s2[l]) for l in range(4) for m in range(l + 1, 4)])
print(f'    det/prod sin = {d/p:.6f} and {d2/p2:.6f} for two random 4-tuples (constant c = -16 expected)')
# (C) + full statement by brute force
for V in range(7, 33, 2):
    k = (V - 3) // 2; C = thmC(V)
    C, d = orient(C)
    s, Minv, _ = signs_and_inv(C)
    assert (s == 1).all(), 'same-sign'
    assert d == k * (k + 1) // 2
    FA = facets(V)
    ok = True; count = None
    for v in range(V):
        L = coords(Minv, C[v][None])[:, 0, :]
        notv = ~(FA == v).any(1)
        assert np.abs(L[notv]).min() > 1e-9
        hit = notv & ((L > 0).all(1) | (L < 0).all(1))
        # index distance in the path labelling = (c - a) mod V computed cyclically from v
        order = [(v + 1 + l) % V for l in range(V - 1)]; pos = {p: l for l, p in enumerate(order)}
        cnt = 0
        for t, h, nv in zip(FA, hit, notv):
            if not nv: continue
            i, j = pos[t[0]] + 1, pos[t[2]] + 1
            if i > j: i, j = j, i
            even = (j - i) % 2 == 0
            if h != even: ok = False
            cnt += h
        if count is None: count = cnt
        assert cnt == count == k * k
    print(f'V={V:2d}: at every vertex, crossing pairs == even-distance pairs ({count} = k^2 = {k*k}), all +1: {ok}')
