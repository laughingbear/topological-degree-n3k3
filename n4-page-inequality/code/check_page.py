"""Exact checks for the forty-seventh addendum (page inequality).

Run from this folder:  python3 -I -B check_page.py
Uses the batch-80 referee's exact-integer library in lib/ (rq.py, pencil.py, evalsys.py).

1. The counterexamples to (P2) in ../data (including a fully coherent one at n = 24): x, sum P_k, tau-, tau+, m (ray definition of coherence),
   and the sign-word criterion for coherence (Proposition 47.9) on every vertex.
2. The exact minimum over all page systems (4-state cyclic DP over vertex cells and sides) of
   sum P_k + tau- + m - x  (the (P2) gap), of sum P_k + tau- + tau+ + m - x (all sign changes), and of
   sum P_k + m - x (no transit term), on the stored polygons.
3. The coherence criterion on 400 random polygons with random pages.
"""
import sys, os, json, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
from rq import det4, sg, cross3, Deg
import pencil, evalsys

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')

def load(name):
    d = json.load(open(os.path.join(DATA, name)))
    H = [tuple(v) for v in d['H']]
    Q = [tuple(v) for v in d['pages_q']] if 'pages_q' in d else None
    return H, Q

print('== 1. counterexamples to (P2): x <= sum P_k + tau- + m')
for name in ['P2_violation_m1_n18.json', 'P2_violation_m0_n18.json']:
    H, Q = load(name)
    e = evalsys.evaluate(H, Q)
    gap = e['x'] - e['SP'] - e['tau_m'] - e['m']
    print(f"{name}: n = {len(H)}, x = {e['x']}, sum P = {e['SP']}, tau- = {e['tau_m']}, tau+ = {e['tau_p']}, m = {e['m']}, "
          f"x - (sum P + tau- + m) = {gap}, sign-word criterion agrees at every vertex: {e['crit_ok']}")
    print(f"   word: {e['word']}")
    assert gap == 1 and e['crit_ok']

H, Q = load('P2_coherent_violation_n24.json')
e = evalsys.evaluate(H, Q)
print(f"P2_coherent_violation_n24.json: n = {len(H)}, x = {e['x']}, sum P = {e['SP']}, tau- = {e['tau_m']}, tau+ = {e['tau_p']}, m = {e['m']}, "
      f"(P2) gap = {e['x'] - e['SP'] - e['tau_m'] - e['m']}, coherent-page gap x - (sum P + tau- + 1) = {e['x'] - e['SP'] - e['tau_m'] - 1}, criterion ok: {e['crit_ok']}")
assert (e['x'], e['SP'], e['tau_m'], e['m']) == (4, 1, 1, 0) and e['crit_ok']

print('== 1b. counterexample to the all-sign-changes variant: x <= sum P_k + tau- + tau+ + m')
H, Q = load('allsign_violation_n18.json')
e = evalsys.evaluate(H, Q)
gap = e['x'] - e['SP'] - e['tau_m'] - e['tau_p'] - e['m']
print(f"allsign_violation_n18.json: n = {len(H)}, x = {e['x']}, sum P = {e['SP']}, tau- = {e['tau_m']}, tau+ = {e['tau_p']}, m = {e['m']}, "
      f"x - (sum P + tau- + tau+ + m) = {gap}, criterion ok: {e['crit_ok']}")
print(f"   word: {e['word']}")
assert gap == 1 and e['crit_ok']

print('== 2. exact minima over all page systems (G < 0 means a violation)')
for name in ['P2_violation_m1_n18.json', 'P2_violation_m0_n18.json', 'allsign_violation_n18.json', 'climb_n18_x24_W.json', 'climb_n18_x24_T5.json',
             'climb_n14_x18_W.json', 'violator_n30_appendixB.json', 'P2_violation_by2_n24.json']:
    H, _ = load(name)
    x = pencil.xH(H)
    if x < 0:
        H = [(-a, b, c, d) for (a, b, c, d) in H]; x = pencil.xH(H)
    g2, _ = pencil.exact_G(H, x, 1, 'minus')
    gall, _ = pencil.exact_G(H, x, 1, 'both')
    gnone, _ = pencil.exact_G(H, x, 1, 'none')
    print(f"{name}: n = {len(H)}, x = {x}, G(P2) = {g2}, G(all sign changes) = {gall}, G(no transit term) = {gnone}")
    if name == 'P2_violation_by2_n24.json':
        assert (g2, gall, gnone) == (-2, -1, -4)
        g0, _ = pencil.exact_G(H, x, 10**4, 'minus')
        print(f"   restricted to fully coherent page systems (m-penalty 10^4): G(P2) = {g0}")
        assert g0 == -2

print('== 3. coherence criterion b_{k-1} = a_k on random polygons and pages')
ok = bad = 0; X = (3, -7, 11, 5)
for s in range(400):
    rng = random.Random(s); n = rng.randint(5, 14); R = 10**6
    H = [tuple(rng.randint(-R, R) for _ in range(4)) for _ in range(n)]
    Q = [tuple(rng.randint(-R, R) for _ in range(4)) for _ in range(n)]
    V = lambda i: H[i % n]
    for k in range(n):
        try:
            Nk = cross3(V(k), Q[k], V(k+1)); Nm = cross3(V(k-1), Q[(k-1) % n], V(k)); g = cross3(Nk, Nm, V(k))
            t1 = sg(det4(V(k), V(k+1), g, X)) * sg(det4(V(k), V(k+1), Q[k], X))
            t2 = sg(det4(V(k-1), V(k), g, X)) * sg(det4(V(k-1), V(k), Q[(k-1) % n], X))
            a = sg(det4(V(k), Q[k], V(k+1), V(k-1))); b = sg(det4(V(k-1), Q[(k-1) % n], V(k), V(k+1)))
            if 0 in (t1, t2, a, b): continue
            if (t1 == t2) == (a == b): ok += 1
            else: bad += 1
        except Deg:
            pass
print(f'criterion agrees with the ray definition at {ok} vertices, disagrees at {bad}')
assert bad == 0
print('ALL CHECKS PASSED')
