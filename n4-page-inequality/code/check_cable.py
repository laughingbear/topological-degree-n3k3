"""Exact check of the cabling counterexample to the page inequality (P) (Theorem 47.15).

Run from this folder:  python3 -I -B check_cable.py [mmax]     (default mmax = 4; m = 6 takes about a minute)
Uses the batch-80 referee's exact-integer library in lib/.

H = ../data/climb_n14_x18_W.json (x = 18; every tip has a page with P_k = 0), u = the strand offsets in ../data/cable14.json.
The m-fold cable H_m has strands L*v_k + 1000*j*u_k + noise (j = 0..m-1), joined into one closed 14m-gon.
For each m: x(H_m) (must equal 18 m^2), the exact sum over tips of the minimum of P_k over all pages, and an independent
evaluation of x and sum P_k on those pages (evalsys).  Also re-evaluates the two stored cables with their stored pages.
"""
import sys, os, json, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
import pencil, evalsys
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')

def minpages(H):
    out = []
    for k in range(len(H)):
        ws, _ = pencil.page_cells(H, k); best = None
        for w in ws:
            P, a, b = pencil.tip_data(H, k, w)
            if best is None or P < best[0]: best = (P, w, a, b)
        out.append(best)
    return out

def mcable(H, u, L, m, seed=7):
    r = random.Random(seed); out = []
    for j in range(m):
        out += [tuple(L*c + j*d*1000 + r.randint(-999, 999) for c, d in zip(v, w)) for v, w in zip(H, u)]
    return out

d = json.load(open(os.path.join(DATA, 'cable14.json')))
H = [tuple(p) for p in d['H14']]; u = [tuple(p) for p in d['u']]
assert H == [tuple(p) for p in json.load(open(os.path.join(DATA, 'climb_n14_x18_W.json')))['H']]
mp = minpages(H)
print('H14: x =', pencil.xH(H), ' sum min P =', sum(q[0] for q in mp), ' word', ' '.join('+-'[q[2] < 0] + '+-'[q[3] < 0] for q in mp))
mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
ok = True
for m in [m for m in (2, 3, 4, 6) if m <= mmax]:
    Hm = mcable(H, u, d['L'], m); x = pencil.xH(Hm); mpm = minpages(Hm); SP = sum(q[0] for q in mpm); n = len(Hm)
    e = evalsys.evaluate(Hm, [q[1] for q in mpm])
    good = (x == 18*m*m == e['x']) and (SP == e['SP'] == m - 1)
    ok &= good
    print(f'm = {m}: n = {n}, x = {x} (18 m^2 = {18*m*m}), sum min P = {SP}; evalsys x = {e["x"]}, sum P = {e["SP"]}, '
          f'tau- = {e["tau_m"]}, tau+ = {e["tau_p"]}, incoherent = {e["m"]}; (x - sum P)/n = {(x - SP)/n:.2f}  {"OK" if good else "MISMATCH"}', flush=True)
for name in ['cable14_m2_n28.json', 'cable14_m3_n42.json']:
    s = json.load(open(os.path.join(DATA, name))); Hs = [tuple(p) for p in s['H']]; Q = [tuple(p) for p in s['pages_q']]
    e = evalsys.evaluate(Hs, Q); good = (e['x'] == s['x'] and e['SP'] == s['sumP']); ok &= good
    print(f'{name}: n = {len(Hs)}, x = {e["x"]}, sum P on the stored pages = {e["SP"]}  {"OK" if good else "MISMATCH"}')
print('ALL OK' if ok else 'FAILED')
