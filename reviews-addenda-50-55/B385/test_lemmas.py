# B385: exact random tests of Lemma 1, Lemma 2 (sign rules, return equation), Lemma 3, Lemma 4 of cp-prove/REPORT.md
import random, math, sys, time
from fractions import Fraction as Fr
from itertools import combinations
from geom import *
random.seed(385)
def rand_polygon(m, Rad=10**6):
    while True:
        ang = sorted(random.uniform(0, 2*math.pi) for _ in range(m))
        z = [(round(Rad*math.cos(a)) + random.randint(-2000, 2000), round(Rad*math.sin(a)) + random.randint(-2000, 2000)) for a in ang]
        if strictly_convex(z): return z
def lemma4(N):
    types = set(); pats = set(); bad = 0; dirbad = 0
    for _ in range(N):
        z = rand_polygon(5); s = [random.randint(-10**6, 10**6) for _ in range(5)]; d = [random.randint(-10**6, 10**6) for _ in range(5)]
        th = []; sg = []
        for i in range(5):
            a, b, c, e = [x for x in range(5) if x != i]
            F = lambda h: O(z, b, c, e)*h[a] - O(z, a, c, e)*h[b] + O(z, a, b, e)*h[c] - O(z, a, b, c)*h[e]
            if F(d) == 0: break
            t = Fr(-F(s), F(d)); th.append(t); sg.append(F(d) > 0)
            # direction check by a direct lower-face test just before and after the flip time (4-point configuration)
            hb = [s[x] + (t-1)*d[x] for x in range(5)]; ha = [s[x] + (t+1)*d[x] for x in range(5)]
            ik_before = G(z, hb, (a, b, c), e) > 0   # triangle abc lower (diagonal ac=ik) iff e above its plane
            ik_after = G(z, ha, (a, b, c), e) > 0
            if not (ik_before != ik_after and (ik_before == (F(d) > 0))): dirbad += 1
        else:
            if len(set(th)) < 5: continue
            asc = sum(th[i] < th[(i+1) % 5] for i in range(5))
            if asc not in (1, 4): bad += 1
            order = tuple(sorted(range(5), key=lambda i: th[i]))
            types.add((tuple(sg), order)); pats.add(tuple(sg))
    print("Lemma 4: %d random integer pentagons (EXACT): violations of the cyclic-monotone rule: %d; wrong directions: %d; sign patterns seen: %d; (pattern, time order) types seen: %d" % (N, bad, dirbad, len(pats), len(types)))
def lemma12(trials, m, p, q, data=None, label=''):
    st = dict(changes=0, l1bad=0, signchecks=0, signbad=0, returns=0, retbad=0, ret_special=0, ret_specialbad=0, posbad=0, slopebad=0, notile=0, twocorner=0, maxturn=0)
    for _ in range(trials):
        if data is None:
            z = rand_polygon(m); s = [random.randint(-10**6, 10**6) for _ in range(m)]; d = [random.randint(-10**6, 10**6) for _ in range(m)]
        else: z, s, d = data
        sw = central_sweep(z, s, d, p, q)
        if not (sw[0][0][0] is None and sw[-1][0][1] is None and all(sw[i][0][1] == sw[i+1][0][0] for i in range(len(sw)-1))): st['notile'] += 1; continue
        ch = []   # (time, kind, J list, T, T2)
        for i in range(len(sw)-1):
            T, T2 = sw[i][1], sw[i+1][1]; t = sw[i][0][1]
            diff = [k for k in range(3) if T[k] != T2[k]]
            if len(diff) != 1: st['twocorner'] += 1; break
            k = diff[0]; u, w = [T[x] for x in range(3) if x != k]; a, a2 = T[k], T2[k]
            OT, OT2 = O(z, *T), O(z, *T2)
            ok = True; J = []
            sgn = 1 if O(z, u, w, a) > 0 else -1
            if sgn*O(z, u, w, a2) <= 0: ok = False
            kap = None
            for i_ in range(m):
                H1 = Fr(G(z, s, T, i_), OT) + t*Fr(G(z, d, T, i_), OT); H2 = Fr(G(z, s, T2, i_), OT2) + t*Fr(G(z, d, T2, i_), OT2)
                if H1 != H2 or H1 < 0: ok = False
                Ji = Fr(G(z, d, T2, i_), OT2) - Fr(G(z, d, T, i_), OT); J.append(Ji)
                dl = sgn*O(z, u, w, i_)
                if dl == 0:
                    if Ji != 0: ok = False
                else:
                    kk = Ji/dl
                    if kap is None: kap = kk
                    if kk != kap or kk <= 0: ok = False
            st['changes'] += 1; st['l1bad'] += (not ok)
            # Lemma 2 sign rules for v in X, not the X-corner
            for v in range(p):
                if v in (T[0], T2[0]): continue
                astar = T[0]
                if k == 0: exp = 1
                elif k == 1: exp = 1 if v > astar else -1
                else: exp = -1 if v > astar else 1
                st['signchecks'] += 1
                if (J[v] > 0) - (J[v] < 0) != exp: st['signbad'] += 1
            ch.append((t, k, J, T, T2))
        else:
            # visits of each v in X and the return equation
            aseq = [T[0] for _, T in sw]
            turns = sum(1 for i in range(1, len(aseq)-1) if 0) 
            for v in range(p):
                idx = [i for i, a in enumerate(aseq) if a == v]
                runs = []
                for i in idx:
                    if runs and runs[-1][1] == i-1: runs[-1][1] = i
                    else: runs.append([i, i])
                for r1, r2 in zip(runs, runs[1:]):
                    t_out = sw[r1[1]][0][1]; t_in = sw[r2[0]][0][0]
                    rs = [c for c in ch if t_out <= c[0] < t_in]
                    tot = sum(c[2][v]*(t_in - c[0]) for c in rs)
                    st['returns'] += 1; st['retbad'] += (tot != 0)
                    # positivity between
                    for c in rs[1:]:
                        part = sum(c2[2][v]*(c[0]-c2[0]) for c2 in rs if c2[0] < c[0])
                        if part <= 0: st['posbad'] += 1
                    # slope after re-entry is 0: all jumps in [t_out, t_in] sum to 0
                    if sum(c[2][v] for c in ch if t_out <= c[0] <= t_in) != 0: st['slopebad'] += 1
                    xs = [sw[i][1][0] for i in range(r1[1]+1, r2[0])]
                    if all(x < v for x in xs):   # a* stays between v and Z
                        st['ret_special'] += 1
                        lhs = sum(abs(c[2][v])*(t_in-c[0]) for c in rs if c[1] == 2); rhs = sum(abs(c[2][v])*(t_in-c[0]) for c in rs if c[1] != 2)
                        if lhs != rhs or any((c[2][v] > 0) != (c[1] != 2) for c in rs): st['ret_specialbad'] += 1
    print("Lemma 1/2: %s m=%d cut (p,q)=(%d,%d) trials=%d (EXACT):" % (label, m, p, q, trials), {k: v for k, v in st.items() if k != 'maxturn'})
    return st
def lemma3(trials, m):
    bad = 0; n = 0; bad2 = 0; n2 = 0
    for _ in range(trials):
        z = rand_polygon(m); s = [random.randint(-10**6, 10**6) for _ in range(m)]; d = [random.randint(-10**6, 10**6) for _ in range(m)]
        i, j = sorted(random.sample(range(m), 2))
        V = list(range(i+1, j))
        if len(V) < 2: continue
        sub = [i] + V + [j]
        for th in [Fr(random.randint(-3000, 3000), 1000) for _ in range(6)]:
            h = [s[x] + th*d[x] for x in range(m)]
            # tau_v with lambda = the affine function through lifted i, j that is constant across the chord direction's normal: use lambda(z)=h_i + (h_j-h_i)*proj ; any choice shifts all tau equally
            dx, dy = z[j][0]-z[i][0], z[j][1]-z[i][1]; L2 = dx*dx+dy*dy
            lam = lambda zz: h[i] + (h[j]-h[i])*Fr((zz[0]-z[i][0])*dx + (zz[1]-z[i][1])*dy, L2)
            tau = {v: (h[v]-lam(z[v]))/abs(O(z, i, j, v)) for v in V}
            vmin = min(V, key=lambda v: tau[v])
            # direct: the v for which every other u of V is above the plane through lifted i, v, j
            direct = [v for v in V if all(G(z, h, (i, v, j), u) > 0 for u in V if u != v)]
            n += 1
            if direct != [vmin]: bad += 1
        # consequence for X = {0,1}: X-corner of the central triangle is 0 iff apex over side (0,1) is in Y
        p, q = 2, random.randint(4, m-2)
        th = Fr(random.randint(-3000, 3000), 1000); h = [s[x] + th*d[x] for x in range(m)]
        apex = [v for v in range(2, m) if all(G(z, h, (0, 1, v), u) > 0 for u in range(2, m) if u != v)]
        cen = [(a, b, c) for a in range(p) for b in range(p, q) for c in range(q, m) if all(G(z, h, (a, b, c), u) > 0 for u in range(m) if u not in (a, b, c))]
        if len(apex) == 1 and len(cen) == 1:
            n2 += 1
            if (cen[0][0] == 0) != (apex[0] < q): bad2 += 1
    print("Lemma 3: m=%d: apex rule tested %d times, failures %d; consequence (X-corner by apex in Y or Z) tested %d, failures %d (EXACT)" % (m, n, bad, n2, bad2))
if __name__ == "__main__":
    t0 = time.time()
    lemma4(20000); print("  time", round(time.time()-t0, 1))
    lemma3(300, 10); print("  time", round(time.time()-t0, 1))
    for (m, p, q, tr) in [(9, 3, 6, 1500), (12, 4, 8, 1200), (12, 2, 7, 800), (14, 5, 9, 600), (16, 3, 11, 300)]:
        lemma12(tr, m, p, q); print("  time", round(time.time()-t0, 1))
