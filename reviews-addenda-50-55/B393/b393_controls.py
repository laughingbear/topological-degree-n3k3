# B393: controls (things that must fail) and a brute-force cross-check of the tail certificates.
from fractions import Fraction as F
from b393_rules import BUILD, check
from b393_proof import cert, quartics, ev, W, plain, bytau, byq, E
import io, sys
# 1. direct checker must reject wrong configurations
def passes(cs, mem):
    r = check(cs, mem); return r['convex'] and r['times'] and not r['faces_bad'] and r['pairs_bad'] == 0
out = []
for name in ('two', 'bottom', 'three', 'four'):
    A = 5
    cs, mem = BUILD[name](A)
    # (a) all times multiplied by -1 (order reversed so that times still rise)
    m2 = [(t, -th) for t, th in reversed(mem)]
    # (b) far corners with heights 0
    cs3 = [c if c[0][0] != 'Z' else (c[0], c[1], c[2], F(0), F(0)) for c in cs]
    # (c) two neighbouring corners exchanged in the cyclic order
    cs4 = list(cs); cs4[0], cs4[1] = cs4[1], cs4[0]
    # (d) one member's partner shifted by one index
    names = set(c[0] for c in cs); t0, th0 = mem[0]
    nm = (t0[0], (t0[1][0], t0[1][1] + 1), t0[2])
    if nm[1] not in names: nm = (t0[0], (t0[1][0], t0[1][1] - 1), t0[2])
    m5 = [(nm, th0)] + mem[1:]
    out.append((name, passes(cs, mem), passes(cs, m2), passes(cs3, mem), passes(cs4, mem), passes(cs, m5)))
for o in out: print('control %-6s A=5: rule %s | times negated %s | far heights 0 %s | order swapped %s | partner shifted %s' % o)
# 2. certificate function must reject a polynomial that is negative only at c = 7
r = F(1, 4 ** 7); p = [r * r - F(1, 4 ** 20), -2 * r, F(1), F(0), F(0)]
print('cert on a quartic negative only at u = 4^-7 (must be None):', cert(p, 0))
# widened boxes must fail somewhere (shows that the box certificates are not vacuous)
def anyfail(delta, vecs):
    v = F(4) ** (-delta)
    for vec in vecs:
        mL, mR, s, k = quartics(*vec, v)
        if cert(mL, 0) is None or cert(mR, delta) is None: return True
    return False
print('widened: bottom row1 with q in [-1, 1] fails:', anyfail(2, [plain(F(1), F(s)) for s in (-1, 1)]))
print('widened: three row1 with tau = +12 fails:', anyfail(0, [plain(F(12), F(0))]))
print('widened: three row5 with t in [1/5, 6] fails:', anyfail(4, [byq(F(0), F(1, 5)), byq(F(0), F(6)), byq(F(1), F(1, 5)), byq(F(1), F(6))]))
# 3. brute force: every box corner polynomial positive at 4^-c for -60 <= c <= 60, c != own
boxes = {
 'bottom row1': (2, [plain(F(1), s * E(13)) for s in (-1, 1)]),
 'bottom row3': (4, [bytau(nu, r) for nu in (F(0), F(1, 12288)) for r in (1 - E(12), 1 + E(12))]),
 'three row1': (0, [plain(F(-12), q) for q in (F(0), 2 * E(10))]),
 'three turn1': (1, [plain(F(8), q) for q in (-E(12), E(12))]),
 'three row3': (2, [plain(F(1), q) for q in (-E(12), E(10))]),
 'three turn2': (3, [plain(F(192, 100), q) for q in (F(3, 100) - E(9), F(3, 100) + E(9))]),
 'three row5': (4, [byq(mu, t) for mu in (F(0), 1 + E(9)) for t in (F(256, 100) * (1 - E(9)), (F(256, 100) + F(1, 64)) * (1 + E(9)))]),
 'four front': (-1, [byq(mu, t) for mu in (F(0), F(39063)) for t in (F(-40000100), F(-39999900))]),
}
for nm, (delta, vecs) in boxes.items():
    v = F(4) ** (-delta); mn = None; bad = 0
    for vec in vecs:
        mL, mR, s, k = quartics(*vec, v)
        for c in range(-60, 61):
            u = F(4) ** (-c)
            for poly, own in ((mL, 0), (mR, delta)):
                if c == own: continue
                val = ev(poly, u)
                if val <= 0: bad += 1
                rel = val / (u ** 4 + u * u + u + 1)
                if mn is None or rel < mn: mn = rel
    print('brute force %-12s: %d corners x 2 sides x 120 values of c, non-positive: %d, smallest value/(u^4+u^2+u+1) = %.3e' % (nm, len(vecs), bad, float(mn)))
