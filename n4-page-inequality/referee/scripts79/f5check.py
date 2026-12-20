import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from coh_rev import *
from pages import min_pages
sys.path[:0] = ['/home/claude/w15/lib', '/home/claude/review78']
from r69 import rec
stats = dict(sys=0, own_cross=0, own_formula_ok=0, Bown_ok=0, Bnon_ok=0, ThetaI_eq_sigma=0, Theta_own=0, tips=0)
for s in range(40):
    rg = random.Random(4242 + s); n = [8, 10, 11, 13][s % 4]
    H = rec(n, rg) if s % 3 == 0 else [rvec(rg, 10**6) for _ in range(n)]
    try:
        x = x_of(H, s)
        if x < 0: H = [(-a, b, c, d) for (a, b, c, d) in H]; x = x_of(H, s)
        r = rvec(rg, 10**7)
        for ws in [min_pages(H, rg, r)[0], rand_pages(H, rg)]:
            for qs in systems(H, ws, r, rg):
                stats['sys'] += 1
                N = normals(H, qs); Hp = pushoff(H)
                g = []
                for k in range(n):
                    gk = cross(N[(k-1) % n], N[k], N[(k+1) % n])
                    if tsign(H, qs, k, gk, r) < 0: gk = neg(gk)
                    g.append(gk)
                Bown_pred = 0; Bown = 0; Bnon = 0; Bnon_pred = 0
                for k in range(n):
                    stats['tips'] += 1
                    vk, vk1 = H[k], H[(k+1) % n]
                    a, b = Hp[k], Hp[(k+1) % n]
                    d0, d1 = Dk(H, qs, k, a), Dk(H, qs, k, b)
                    T = (vk, vk1, g[k])
                    v = seg_tri(a, b, *T); Bown += v
                    if (d0 > 0) != (d1 > 0):
                        stats['own_cross'] += 1
                        iota = 1 if d1 > 0 else -1
                        y = add(scal(abs(Dk(H, qs, k, H[(k+2) % n])), H[(k-1) % n]), scal(abs(Dk(H, qs, k, H[(k-1) % n])), H[(k+2) % n]))
                        side = tsign(H, qs, k, y, r)
                        pred = -iota if side > 0 else 0
                        Bown_pred += pred
                        stats['own_formula_ok'] += (pred == v)
                    # Theta_k own-edge
                    stats['Theta_own'] += abs(seg_tri(a, b, neg(vk), neg(vk1), g[k]))
                    # nonadjacent crossings inside Theta*_k with sign -iota
                    for l in range(n):
                        if l in (k, (k-1) % n, (k+1) % n): continue
                        vv = seg_tri(Hp[l], Hp[(l+1) % n], *T); Bnon += vv
                        a2, b2 = Hp[l], Hp[(l+1) % n]
                        e0, e1 = Dk(H, qs, k, a2), Dk(H, qs, k, b2)
                        if (e0 > 0) != (e1 > 0):
                            c = add(scal(abs(e1), a2), scal(abs(e0), b2))
                            al, be, t = coords(vk, vk1, g[k], c, r)
                            if al > 0 and be > 0 and t > 0: Bnon_pred += -(1 if e1 > 0 else -1)
                    # I(H', Theta_k) vs sigma_k(-g_k)
                    It = sum(seg_tri(Hp[l], Hp[(l+1) % n], neg(vk), neg(vk1), g[k]) for l in range(n))
                    qq = list(qs); qq[k] = neg(g[k])
                    stats['ThetaI_eq_sigma'] += (It == tip_counts(H, qq, k, r)['sigma'])
                stats['Bown_ok'] += (Bown == Bown_pred); stats['Bnon_ok'] += (Bnon == Bnon_pred)
    except Degen as e:
        print('degen', s, e)
print(json.dumps(stats))
