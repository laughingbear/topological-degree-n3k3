"""One full referee check of Theorem L for a vertex map C given in a cyclic (Gale) order."""
from itertools import combinations
import numpy as np
from lib import (det, sgn, gale_facets, orient, s_values, n0, lk_exact, fan_chain, cone_chain, neg,
                 rank_and_null, random_u, is_vertex_map, triangle_arc, polygon_arcs)
import gauss


def arcs_meet(a, b):
    """Do the short arcs [a0,a1] and [b0,b1] have a common point?  Exact."""
    cols = [a[0], a[1], [-x for x in b[0]], [-x for x in b[1]]]
    for k in range(2, 5):
        for S in combinations(range(4), k):
            if not (any(i < 2 for i in S) and any(i >= 2 for i in S)):
                continue
            r, nn = rank_and_null([cols[i] for i in S])
            if r == k - 1:
                v = nn[0]
                if all(x > 0 for x in v) or all(x < 0 for x in v):
                    return True
    return False


def full_check(C, rng, nrng, n_u=4, numeric=True, norm_facet=None):
    """Returns a dict of results.  Raises AssertionError on any internal inconsistency other than the
    relation under test; the relation lk = 2*deg itself is only RECORDED (fields 'lk_*', 'deg')."""
    V = len(C)
    assert is_vertex_map(C)
    F = gale_facets(V)
    o = orient(F)                       # README rule, +1 on first facet = (0,1,2,3)
    assert F[0] == (0, 1, 2, 3)
    s = s_values(F, o, C)
    res = {"V": V}

    # Lemma B: s_G = sign D_ij
    bad = 0
    for i in range(V):
        for j in range(V):
            T = (i, (i + 1) % V, j, (j + 1) % V)
            if len(set(T)) == 4 and s[tuple(sorted(T))] != sgn(det([C[v] for v in T])):
                bad += 1
    res["lemmaB_bad"] = bad

    # Lemma A (+ embeddedness of Gamma)
    X, Y = C, neg(C)
    ax, ay = polygon_arcs(X), polygon_arcs(Y)
    res["lemmaA_bad"] = sum(arcs_meet(a, b) for a in ax for b in ay)
    res["gamma_selfcross"] = sum(arcs_meet(ax[i], ax[j]) for i in range(V) for j in range(i + 1, V)
                                 if (j - i) % V not in (1, V - 1))

    # degree from the definition at several generic u and at -u
    vals, us = [], []
    while len(us) < n_u:
        u = random_u(rng)
        try:
            a, cov = n0(F, s, C, u)
            b, _ = n0(F, s, C, [-x for x in u])
        except ValueError:
            continue
        us.append(u); vals += [a, b]
    res["n0_values"] = sorted(set(vals))
    assert len(set(vals)) == 1, ("n_0 depends on u", vals)
    res["deg"] = vals[0]

    # exact lk, section 2, chains different from the proof's
    res["lk_fan0"], res["pts_fan0"] = lk_exact(X, Y, fan_chain(X, 0))
    k = V // 2
    res["lk_fank"], _ = lk_exact(X, Y, fan_chain(X, k))
    while True:
        apex = random_u(rng, 50)
        try:
            res["lk_cone_random_apex"], _ = lk_exact(X, Y, cone_chain(X, apex))
            break
        except ValueError:
            continue
    # symmetric version: chain spanning -Gamma, intersected with Gamma
    res["lk_swapped_fan0"], _ = lk_exact(Y, X, fan_chain(Y, 0))
    # the proof's own chain (cone from -u), evaluated literally, and the count of intersection points
    u = us[0]
    lkp, pts = lk_exact(X, Y, cone_chain(X, [-x for x in u]))
    _, cov = n0(F, s, C, u)
    res["lk_cone_minus_u"], res["pts_cone_minus_u"], res["covering_facets"] = lkp, pts, len(cov)

    if numeric:
        g = gauss.lk_numeric(X, Y, nrng)
        res["lk_gauss"] = [round(float(v), 9) for v, _, _ in g]
        res["gauss_m"] = [m for _, m, _ in g]
        res["gauss_certified"] = [bool(mg > 0) for _, _, mg in g]
        res["gauss_int_err"] = max(abs(v - round(v)) for v, _, _ in g)
    return res


def verdict(res):
    """sign relation observed: returns '+', '-', '0' (deg = 0 = lk), or 'FAIL'."""
    lks = {res["lk_fan0"], res["lk_fank"], res["lk_cone_random_apex"], res["lk_swapped_fan0"], res["lk_cone_minus_u"]}
    if len(lks) != 1:
        return "FAIL(exact lks disagree)"
    lk = lks.pop()
    if "lk_gauss" in res and any(round(v) != lk for v in res["lk_gauss"]):
        return "FAIL(gauss != exact)"
    if res["lemmaB_bad"] or res["lemmaA_bad"]:
        return "FAIL(lemma)"
    if res["pts_cone_minus_u"] != 2 * res["covering_facets"]:
        return "FAIL(points)"
    d = res["deg"]
    if lk == 0 and d == 0:
        return "0"
    if lk == 2 * d:
        return "+"
    if lk == -2 * d:
        return "-"
    return "FAIL(|lk| != 2|deg|)"
