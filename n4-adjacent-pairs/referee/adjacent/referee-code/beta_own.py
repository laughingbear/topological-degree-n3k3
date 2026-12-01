# my own computation of beta(y,X): maximum of w_y(C)+w_y(C^(X)) in the sign model of Lemma M (p_j,q_j free per slot, tau_k per path vertex)
import itertools
from functools import lru_cache
def _twisted(V, X):
    """relative position: y = 0. returns eps for y-1, y+1 and path vertices 2..V-2"""
    e = lambda v: -1 if v % V in X else 1
    return e(-1), e(1), [e(v) for v in range(2, V - 1)]
def slot_gain(tl, tr, em, ep, el, er):
    """best contribution of one slot to w(C)+w(C^X), given tau at its left/right vertex (base values)"""
    best = 0
    for p in (1, -1):
        for q in (1, -1):
            v = 0
            if p == q == tr == -tl: v += p
            p2, q2, tl2, tr2 = p * em * el * er, q * ep * el * er, tl * em * ep * el, tr * em * ep * er
            if p2 == q2 == tr2 == -tl2: v += p2
            best = max(best, v)
    return best
@lru_cache(None)
def beta_dp(V, X):
    X = frozenset(X); em, ep, e = _twisted(V, X); m = V - 3
    cur = {1: 0, -1: 0}
    for i in range(m - 1):
        cur = {tr: max(cur[tl] + slot_gain(tl, tr, em, ep, e[i], e[i + 1]) for tl in (1, -1)) for tr in (1, -1)}
    return max(cur.values())
def beta_brute(V, X):
    """no DP: enumerate all tau, p, q jointly"""
    X = frozenset(X); em, ep, e = _twisted(V, X); m = V - 3; best = -99
    for tau in itertools.product((1, -1), repeat=m):
        for pq in itertools.product(((1, 1), (1, -1), (-1, 1), (-1, -1)), repeat=m - 1):
            v = 0
            for i, (p, q) in enumerate(pq):
                if p == q == tau[i + 1] == -tau[i]: v += p
                p2, q2 = p * em * e[i] * e[i + 1], q * ep * e[i] * e[i + 1]; a2, b2 = tau[i] * em * ep * e[i], tau[i + 1] * em * ep * e[i + 1]
                if p2 == q2 == b2 == -a2: v += p2
            best = max(best, v)
    return best
