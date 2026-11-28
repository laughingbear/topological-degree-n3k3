"""Numerical linking number (floating point; the ONLY floating-point part of the referee's work).

Route: stereographic projection S^3 \\ {p} -> R^3 from a pole p, subdivision of every great-circle arc
into m pieces, then the Gauss linking integral of the two inscribed space polygons, evaluated in closed
form per pair of straight segments (signed solid angle, Klenin-Langowski 2000) -- so the only numerical
errors are (a) round-off, visible as the distance of the result from an integer, and (b) replacing the
projected circular arcs by chords, controlled by `certificate` below.

Orientation bookkeeping (all verified in 00_conventions.py):
  * phi_p(x) = (x.f1, x.f2, x.f3) / (1 - x.p) with (f1,f2,f3,p) orthonormal, det(f1,f2,f3,p) = +1, maps
    the orientation of S^3 of section 2 to the right-handed orientation of R^3;
  * in right-handed R^3 the function gauss_polygons returns Sigma.B with the sign rule
    "(tangent basis of Sigma, tangent of B) right-handed = +1", i.e. the R^3 analogue of section 2.
"""
import numpy as np


def frame(p):
    p = np.asarray(p, float)
    p = p / np.linalg.norm(p)
    Q, _ = np.linalg.qr(np.column_stack([p, np.eye(4)]))
    f = [Q[:, 1], Q[:, 2], Q[:, 3]]
    if np.linalg.det(np.array([f[0], f[1], f[2], p])) < 0:
        f[0] = -f[0]
    return np.array(f), p


def stereo(X, f, p):
    X = np.asarray(X, float)
    return (X @ f.T) / (1.0 - X @ p)[:, None]


def subdivide(C, m):
    """Points on the closed spherical polygon through C_i/|C_i|: m pieces per arc (slerp)."""
    X = np.array(C, float)
    X /= np.linalg.norm(X, axis=1)[:, None]
    n = len(X)
    pts = []
    for i in range(n):
        a, b = X[i], X[(i + 1) % n]
        th = np.arccos(np.clip(a @ b, -1, 1))
        t = np.arange(m) / m
        pts.append((np.sin((1 - t) * th)[:, None] * a + np.sin(t * th)[:, None] * b) / np.sin(th))
    return np.vstack(pts)


def gauss_polygons(P, Q):
    """Gauss linking integral of two closed polygons in R^3 (rows = vertices), closed form."""
    P2, Q2 = np.roll(P, -1, axis=0), np.roll(Q, -1, axis=0)
    tot = 0.0
    r34 = Q2 - Q
    for a, b in zip(P, P2):
        r13, r14, r23, r24 = Q - a, Q2 - a, Q - b, Q2 - b
        r12 = b - a
        def unit(v):
            nrm = np.linalg.norm(v, axis=1)[:, None]
            return np.divide(v, nrm, out=np.zeros_like(v), where=nrm > 0)
        n1 = unit(np.cross(r13, r14)); n2 = unit(np.cross(r14, r24))
        n3 = unit(np.cross(r24, r23)); n4 = unit(np.cross(r23, r13))
        def asin_dot(u, v):
            return np.arcsin(np.clip(np.einsum('ij,ij->i', u, v), -1, 1))
        om = asin_dot(n1, n2) + asin_dot(n2, n3) + asin_dot(n3, n4) + asin_dot(n4, n1)
        sg = np.sign(np.einsum('ij,ij->i', np.cross(r34, r12[None, :]), r13))
        tot += float(np.sum(om * sg))
    return tot / (4 * np.pi)


def gauss_midpoint(P, Q):
    """Brute-force midpoint rule for (1/4pi) oint oint (r1-r2).(dr1 x dr2)/|r1-r2|^3 -- used only to
    validate the closed form and fix its sign."""
    dP, dQ = np.roll(P, -1, axis=0) - P, np.roll(Q, -1, axis=0) - Q
    mP, mQ = P + dP / 2, Q + dQ / 2
    tot = 0.0
    for a, da in zip(mP, dP):
        r = a - mQ
        tot += float(np.sum(np.einsum('ij,ij->i', r, np.cross(da[None, :], dQ)) / np.linalg.norm(r, axis=1) ** 3))
    return tot / (4 * np.pi)


def segseg_min(P, Q):
    """Minimum distance between two closed polygons in R^3 (true segment-segment distances)."""
    P2, Q2 = np.roll(P, -1, axis=0), np.roll(Q, -1, axis=0)
    d2 = Q2 - Q
    e = np.einsum('ij,ij->i', d2, d2)
    best = np.inf
    for p1, q1 in zip(P, P2):
        d1 = q1 - p1
        r = p1 - Q
        a = d1 @ d1
        f = np.einsum('ij,ij->i', d2, r)
        c = r @ d1
        b = d2 @ d1
        den = a * e - b * b
        s = np.where(den > 1e-300, np.clip((b * f - c * e) / np.where(den > 1e-300, den, 1), 0, 1), 0.0)
        t = (b * s + f) / e
        s = np.where(t < 0, np.clip(-c / a, 0, 1), np.where(t > 1, np.clip((b - c) / a, 0, 1), s))
        t = np.clip(t, 0, 1)
        diff = (p1 + s[:, None] * d1) - (Q + t[:, None] * d2)
        best = min(best, float(np.min(np.linalg.norm(diff, axis=1))))
    return best


def certificate(CX, CY, m, f, p):
    """Returns (P, Q, margin): margin = (distance between the two inscribed polygons, true
    segment-segment minimum) - 4*(devP + devQ), where dev = largest distance between the image of the
    midpoint of an arc piece and the midpoint of its chord (the factor 4 instead of 1 is a safety factor
    for 'deviation at the midpoint' versus 'maximal deviation').  margin > 0 means that the straight-line
    homotopy from each projected curve to its inscribed polygon stays away from the other one, so the
    polygons have the linking number of the true curves.  (A floating-point estimate, not interval
    arithmetic.)"""
    SX, SY = subdivide(CX, m), subdivide(CY, m)
    SX2, SY2 = subdivide(CX, 2 * m), subdivide(CY, 2 * m)
    P, Q = stereo(SX, f, p), stereo(SY, f, p)
    P2, Q2 = stereo(SX2, f, p), stereo(SY2, f, p)
    devP = np.max(np.linalg.norm(P2[1::2] - (P + np.roll(P, -1, axis=0)) / 2, axis=1))
    devQ = np.max(np.linalg.norm(Q2[1::2] - (Q + np.roll(Q, -1, axis=0)) / 2, axis=1))
    margin = segseg_min(P, Q) - 4 * (devP + devQ)
    return P, Q, margin


def lk_numeric(CX, CY, rng, m0=16, mmax=512, npoles=2):
    """Numerical lk of the spherical polygons through CX and CY.  Returns list of
    (value, m, margin) for `npoles` different poles; each value should be an integer up to round-off."""
    out = []
    X = np.array(CX, float); X /= np.linalg.norm(X, axis=1)[:, None]
    Y = np.array(CY, float); Y /= np.linalg.norm(Y, axis=1)[:, None]
    poles = []
    cand = rng.normal(size=(400, 4))
    cand /= np.linalg.norm(cand, axis=1)[:, None]
    dense = np.vstack([subdivide(CX, 8), subdivide(CY, 8)])
    score = np.max(cand @ dense.T, axis=1)          # want the pole far from both curves
    order = np.argsort(score)
    poles = [cand[order[0]], cand[order[1]]][:npoles]
    for p in poles:
        f, p = frame(p)
        m = m0
        while True:
            P, Q, margin = certificate(CX, CY, m, f, p)
            if margin > 0 or m >= mmax:
                break
            m *= 2
        out.append((gauss_polygons(P, Q), m, margin))
    return out
