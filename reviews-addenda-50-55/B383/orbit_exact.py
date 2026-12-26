# Reader B383: exact test (python integers and fractions only) of
#   "every face with three hinged (interior) corners contains a balanced pair"
# on an orbit set of my own: R strings {D^i h_q : 0 <= i < m}, D = diag(d).
# Vector form: a triple {a,b,c} is a FACE if a linear function y on R^5 is 0 on a,b,c and > 0 on all other vectors.
import sys, itertools, math
from fractions import Fraction as F

def det(M):
    # exact integer determinant by Bareiss
    M = [row[:] for row in M]; n = len(M); sign = 1; prev = 1
    for k in range(n-1):
        if M[k][k] == 0:
            for i in range(k+1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]; sign = -sign; break
            else:
                return 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                M[i][j] = (M[i][j]*M[k][k] - M[i][k]*M[k][j]) // prev
        prev = M[k][k]
    return sign*M[n-1][n-1]

def functional(a, b, c, e):
    # coefficients u with u.x = det(a,b,c,e,x)
    rows = [a, b, c, e]
    u = []
    for j in range(5):
        minor = [[r[i] for i in range(5) if i != j] for r in rows]
        u.append((-1)**(4+j) * det(minor))
    return u

def cross(p, q): return p[0]*q[1] - p[1]*q[0]
def dot2(p, q): return p[0]*q[0] + p[1]*q[1]

E1 = [1, 0, 0, 0, 0]; E2 = [0, 1, 0, 0, 0]; E3 = [0, 0, 1, 0, 0]

def face_cone(pts, ia, ib, ic):
    """Return None if {a,b,c} is not a face; else two integer functionals y1, y2 (extreme rays of the
    closed cone of functions >= 0 on all points, 0 on a,b,c) -- every y = s*y1+t*y2, s,t>0 is a strict witness."""
    a, b, c = pts[ia], pts[ib], pts[ic]
    u = functional(a, b, c, E1); v = functional(a, b, c, E2)
    if all(x == 0 for x in u) or all(x == 0 for x in v) or all(u[i]*v[j] == u[j]*v[i] for i in range(5) for j in range(5)):
        v = functional(a, b, c, E3)
        if all(u[i]*v[j] == u[j]*v[i] for i in range(5) for j in range(5)):
            raise RuntimeError("degenerate basis")
    lo = None; hi = None; c0 = None   # constraint vectors c_x in Z^2 must lie in an open half plane
    for ix, x in enumerate(pts):
        if ix in (ia, ib, ic): continue
        cx = (sum(u[i]*x[i] for i in range(5)), sum(v[i]*x[i] for i in range(5)))
        if cx == (0, 0): return None            # a fourth point on every hyperplane through a,b,c
        if c0 is None:
            c0 = cx; lo = cx; hi = cx; continue
        # maintain the angular hull [lo, hi] (lo clockwise-most, hi counterclockwise-most), opening < pi
        if cross(lo, cx) >= 0 and cross(cx, hi) >= 0:
            if cross(lo, cx) == 0 and dot2(lo, cx) < 0: return None
            if cross(cx, hi) == 0 and dot2(cx, hi) < 0: return None
            continue                                   # inside the current hull
        # outside: extend on the nearer side
        if cross(hi, cx) > 0 and cross(lo, cx) > 0:    # counterclockwise of hi, still < pi from lo
            hi = cx
        elif cross(cx, lo) > 0 and cross(cx, hi) > 0:  # clockwise of lo, still < pi from hi
            lo = cx
        else:
            return None                                # hull would reach an angle >= pi
        if cross(lo, hi) < 0: return None
    # dual cone: w with lo.w >= 0 and hi.w >= 0 ; extreme rays p1 (perp to lo), p2 (perp to hi)
    p1 = (-lo[1], lo[0])       # rotate lo by +90: p1.lo = 0, p1.hi = cross(lo,hi) >= 0
    p2 = (hi[1], -hi[0])       # rotate hi by -90: p2.hi = 0, p2.lo = cross(lo,hi) >= 0
    if cross(lo, hi) == 0:     # all constraint vectors parallel: dual cone is a half plane
        p1 = (-lo[1], lo[0]); p2 = (lo[1], -lo[0])
        y0 = [lo[0]*u[i] + lo[1]*v[i] for i in range(5)]
        return [y0, y0]
    y1 = [p1[0]*u[i] + p1[1]*v[i] for i in range(5)]
    y2 = [p2[0]*u[i] + p2[1]*v[i] for i in range(5)]
    return [y1, y2]

def run(d, hs, m, kappa_list, label):
    R = len(hs)
    pts = []; tag = []
    for q, h in enumerate(hs):
        for i in range(m):
            pts.append([h[l]*d[l]**i for l in range(5)]); tag.append((q, i))
    n = len(pts)
    dmin, dmax = min(d), max(d)
    theta = min(F(abs(d[i]-d[j]), dmin) for i in range(5) for j in range(i+1, 5))
    Lam = F(dmax, dmin)
    kap_rep = theta/(7*Lam**2)
    print("==", label, ": d =", d, " strings:", hs, " m =", m, " n =", n)
    print("   theta =", theta, " Lam =", Lam, " kappa(report) = theta/(7 Lam^2) =", kap_rep, "= %.3g" % float(kap_rep))
    hinged = [0 < tag[p][1] < m-1 for p in range(n)]
    faces = []
    for ia, ib, ic in itertools.combinations(range(n), 3):
        r = face_cone(pts, ia, ib, ic)
        if r is not None: faces.append(((ia, ib, ic), r))
    used = set(p for f, _ in faces for p in f)
    print("   faces found:", len(faces), "; points that are corners of some face:", len(used), "of", n)
    edges = set()
    for f, _ in faces:
        edges.update([(f[0], f[1]), (f[0], f[2]), (f[1], f[2])])
    print("   pairs lying in a face (edges):", len(edges), "; check triangles = 2*(edges - corners) (true for every 4-dimensional convex shape made of tetrahedra):", len(faces) == 2*(len(edges) - len(used)))
    # exact re-check of each face witness y = y1+y2 : zero on corners, > 0 elsewhere
    for f, (y1, y2) in faces:
        y = [y1[i]+y2[i] for i in range(5)]
        for ix, x in enumerate(pts):
            val = sum(y[i]*x[i] for i in range(5))
            assert (val == 0) if ix in f else (val > 0), (f, ix)
    def ratio(a, b, l, lp):
        return F(abs(a[l]*b[lp]), abs(a[lp]*b[l]))
    def balanced(a, b, kap):
        k2 = kap*kap
        for l in range(5):
            for lp in range(l+1, 5):
                r = ratio(a, b, l, lp)
                if k2 <= r and r*k2 <= 1: return True
        return False
    f3 = [(f, r) for f, r in faces if all(hinged[p] for p in f)]
    print("   faces with three hinged corners:", len(f3))
    for kap, name in kappa_list(theta, Lam):
        tot_bal = sum(1 for p in range(n) for q in range(p+1, n) if balanced(pts[p], pts[q], kap))
        bad = 0
        for f, _ in f3:
            if not any(balanced(pts[f[i]], pts[f[j]], kap) for i, j in ((0,1),(0,2),(1,2))): bad += 1
        print("   kappa %-26s = %.3g : balanced pairs %d of %d ; faces with 3 hinged corners and NO balanced pair: %d" % (name, float(kap), tot_bal, n*(n-1)//2, bad))
    # hinge lemma itself, exactly, on the two extreme functions and their sum, for every hinged corner
    minthird = None; cnt = 0; viol = 0
    for f, (y1, y2) in faces:
        for y in (y1, y2, [y1[i]+y2[i] for i in range(5)]):
            for p in f:
                if not hinged[p]: continue
                a = pts[p]
                t = sorted((abs(y[l]*a[l]) for l in range(5)), reverse=True)
                assert t[0] > 0
                # hypotheses hold exactly
                assert sum(y[l]*a[l] for l in range(5)) == 0
                assert sum(y[l]*a[l]*d[l] for l in range(5)) >= 0
                assert sum(F(y[l]*a[l], d[l]) for l in range(5)) >= 0
                r3 = F(t[2], t[0]); cnt += 1
                if r3 < kap_rep: viol += 1
                if minthird is None or r3 < minthird: minthird = r3
    print("   hinge lemma on real faces: (corner, function) cases %d, violations of third/largest >= kappa(report): %d, smallest third/largest seen = %.4g" % (cnt, viol, float(minthird) if minthird is not None else float('nan')))
    # how balanced the best pair of a face really is, in units of exponent steps
    worst = 0
    for f, _ in f3:
        best = None
        for i, j in ((0,1),(0,2),(1,2)):
            a, b = pts[f[i]], pts[f[j]]
            for l in range(5):
                for lp in range(l+1, 5):
                    r = ratio(a, b, l, lp); val = abs(math.log(r.numerator) - math.log(r.denominator))
                    if best is None or val < best: best = val
        worst = max(worst, best)
    print("   over faces with 3 hinged corners: max over faces of (min over pairs and l,l' of |log ratio|) = %.4g ; allowed by lemma 2 log(1/kappa) = %.4g" % (worst, 2*math.log(1/float(kap_rep))))
    # exponent-distance statistic (for comparison with the solver's script, read afterwards)
    md = 0; cross_only = 0
    for f, _ in f3:
        ds = []
        for i, j in ((0,1),(0,2),(1,2)):
            ds.append(abs(tag[f[i]][1]-tag[f[j]][1]))
        md = max(md, min(ds))
    print("   over faces with 3 hinged corners: max over faces of (min over pairs of |i - j|) =", md)
    return pts, tag, faces

if __name__ == "__main__":
    which = sys.argv[1]
    def kl(theta, Lam):
        return [(theta/(7*Lam**2), "theta/(7 Lam^2) [report]"), (theta/(3*Lam*(Lam-1)), "theta/(3 Lam(Lam-1)) [mine]")]
    if which == "small":
        run([1, 2, 3, 5, 7], [[1,1,1,1,1], [1,2,1,3,1], [2,1,3,1,1]], 7, kl, "small set, 3 strings of 7")
    if which == "long":
        m = int(sys.argv[2])
        run([1, 10, 100, 1000, 10000], [[1,1,1,1,1], [1,2,1,3,1]], m, kl, "two strings on scaled moment curves")
    if which == "long3":
        m = int(sys.argv[2])
        run([1, 10, 100, 1000, 10000], [[1,1,1,1,1], [1,2,1,3,1], [3,1,2,1,1]], m, kl, "three strings on scaled moment curves")
