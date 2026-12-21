"""Batch 92 referee: Theorem B.  P = P(V; rho-1, rho), V = 2n, z of frequency rho-1, w of frequency rho.
(1) criterion G2 < (n/(rho-1) - 2) eps, evaluated in interval arithmetic;
(2) lemma-free interval branch-and-bound test of pi(P) cap pi(A(H u Q)) = empty (edge 0 vs every antipodal skip edge k);
    where it is not certified, a float sign-change search for genuine crossings (labelled float);
(3) certified-float lk code: x2 of the twist of P(V; n-rho, n-rho+1) and of P(V; rho-1, rho), vs 2 rho (rho-1)."""
from fractions import Fraction as Fr
from mpmath import iv
import math, sys, json
sys.path.insert(0, 'lk')
from lkw import screw, x2, safe
iv.dps = 30
PI = iv.pi
def F(q): return iv.mpf(q.numerator) / q.denominator
def rep(q):
    q = q - 2 * ((q + 1) // 2)
    return Fr(1) if q == -1 else q
def hfun(al, kap):  # F(al) - al for the chord graph tan F = kap tan al
    s = iv.sin(al); c = iv.cos(al)
    return iv.atan2((kap - 1) * s * c / (1 + (kap - 1) * s * s), iv.mpf(1))
def lt(A, B): return A.b < B.a

def G2crit(n, rho):
    eps = PI / n
    if 2 * rho - 1 <= Fr(n, 2): G2 = eps
    else:
        k2 = iv.tan(rho * eps) / iv.tan((rho - 1) * eps)
        G2 = iv.atan2((k2 - 1) / (2 * iv.sqrt(k2)), iv.mpf(1))
    rhs = (iv.mpf(n) / (rho - 1) - 2) * eps
    if lt(G2, rhs): return True
    if lt(rhs, G2): return False
    return None

def pair_free(e, f, maxdepth=45):
    """e, f = (u0, v0, p1, p2) in units of pi (Fractions), steps p1,p2 in (0,1). True: certified disjoint projections.
    False: undecided (possible crossing)."""
    u0, v0, p1, p2 = e; w0, x0, q1, q2 = f
    dX = rep((w0 + q1 / 2) - (u0 + p1 / 2)); dY = rep((x0 + q2 / 2) - (v0 + p2 / 2))
    # need alpha - beta = dX (unique since |alpha - beta| <= (p1+q1)/2 < 1), F_e(alpha) - F_f(beta) = dY
    lo = max(-p1 / 2, dX - q1 / 2); hi = min(p1 / 2, dX + q1 / 2)
    if lo > hi: return True
    ke = iv.tan(PI * F(p2) / 2) / iv.tan(PI * F(p1) / 2); kf = iv.tan(PI * F(q2) / 2) / iv.tan(PI * F(q1) / 2)
    dXi = PI * F(dX); dYi = PI * F(dY)
    stack = [(iv.mpf([(PI * F(lo)).a, (PI * F(hi)).b]), 0)]
    while stack:
        A, d = stack.pop()
        B = A - dXi
        H = (A + hfun(A, ke)) - (B + hfun(B, kf)) - dYi
        if lt(H, iv.mpf(0)) or lt(iv.mpf(0), H): continue
        if d >= maxdepth: return False
        mid = iv.mpf(A.mid)
        stack.append((iv.mpf([A.a, mid.b]), d + 1)); stack.append((iv.mpf([mid.a, A.b]), d + 1))
    return True

def float_crossings(e, f, N=20000):
    u0, v0, p1, p2 = [float(t) * math.pi for t in e]; w0, x0, q1, q2 = [float(t) * math.pi for t in f]
    def Ff(al, a1, a2):
        k = math.tan(a2 / 2) / math.tan(a1 / 2); s, c = math.sin(al), math.cos(al)
        return al + math.atan((k - 1) * s * c / (1 + (k - 1) * s * s))
    def wrap(t): return (t + math.pi) % (2 * math.pi) - math.pi
    dX = wrap((w0 + q1 / 2) - (u0 + p1 / 2)); dY = wrap((x0 + q2 / 2) - (v0 + p2 / 2))
    lo = max(-p1 / 2, dX - q1 / 2); hi = min(p1 / 2, dX + q1 / 2)
    if lo > hi: return 0
    cnt = 0; prev = None
    for i in range(N + 1):
        al = lo + (hi - lo) * i / N
        H = Ff(al, p1, p2) - Ff(al - dX, q1, q2) - dY
        if prev is not None and (H > 0) != (prev > 0): cnt += 1
        prev = H
    return cnt

def projection_test(n, rho):
    V = 2 * n
    ph1 = Fr(rho - 1, n); ph2 = Fr(rho, n)
    e = (Fr(0), Fr(0), ph1, ph2)
    undec = []
    for k in range(V):
        f = (k * ph1 + 1, k * ph2 + 1, 2 * ph1, 2 * ph2)
        if not pair_free(e, f): undec.append((k, float_crossings(e, f)))
    return undec

if __name__ == '__main__':
    Vmax = int(sys.argv[1]); out = []
    for V in range(10, Vmax + 1, 2):
        n = V // 2
        for rho in range(2, n):
            if not 2 * rho < n: break
            c = G2crit(n, rho)
            und = projection_test(n, rho)
            r = n - rho
            Pt = screw(V, r, r + 1).twist()
            xt = safe(x2, Pt); xp = safe(x2, screw(V, rho - 1, rho)); xc = safe(x2, screw(V, rho, rho - 1))
            rec = dict(V=V, rho=rho, crit=c, proj_free=(len(und) == 0), undecided=und, x2twist=xt, x2P=xp, x2Psw=xc,
                       target=2 * rho * (rho - 1))
            out.append(rec)
            flag = ''
            if c and und: flag += ' CRIT-BUT-NOT-FREE'
            if xt != rec['target'] or xp != rec['target']: flag += ' X2MISMATCH'
            if flag or not c: print(rec, flag, flush=True)
    json.dump(out, open('thmB.json', 'w'))
    print('cases', len(out), 'crit True', sum(o['crit'] is True for o in out), 'crit None', sum(o['crit'] is None for o in out),
          'proj free', sum(o['proj_free'] for o in out),
          'x2twist ok', sum(o['x2twist'] == o['target'] for o in out), 'x2P ok', sum(o['x2P'] == o['target'] for o in out))
