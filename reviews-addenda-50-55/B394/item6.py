# Item 6: stored weak solutions -> translation -> all three-term relations, members are faces.  Own code only (lib.py).
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sys, json, itertools
from fractions import Fraction as Fr
from lib import *
for fn in sys.argv[1:]:
    d = json.load(open(fn)); m = d['m']; fam = [tuple(sorted(x)) for x in d['family']]; times = [Fr(x) for x in d['times']]
    T = {}; raw = {}
    for k, (t, dr) in d['quads'].items(): Q = tuple(map(int, k.split('_'))); T[Q] = Fr(t); raw[Q] = dr
    assert len(T) == len(list(itertools.combinations(range(m), 4)))
    ties_all = len(T) - len(set(T.values()))
    ties3 = sum(T[Q1] == T[Q2] for Q1, Q2 in itertools.combinations(T, 2) if len(set(Q1) & set(Q2)) == 3); assert ties3 == 0
    res = {}
    for conv in (1, -1):      # conv = +1: stored dir 1 means my D = +1 ; conv = -1: stored dir 1 means my D = -1 (B390's direction +)
        D = {Q: conv * (1 if raw[Q] else -1) for Q in T}
        bad = 0
        for Ft, t in zip(fam, times):
            for w in range(m):
                if w in Ft: continue
                Q, st = need_state(Ft, w); bad += D[Q] * sgn(t - T[Q]) != st
        res[conv] = bad
    conv = min(res, key=res.get); D = {Q: conv * (1 if raw[Q] else -1) for Q in T}
    # R5 by my own criterion: the sign of the five corners agrees from all pairs of quadruples (= the 20 types, m5.py)
    r5bad = 0
    for Pt in itertools.combinations(range(m), 5):
        r5bad += len({five_sign(Pt, ia, ib, T, D) for ia, ib in itertools.combinations(range(5), 2)}) != 1
    chi = translate(m, T, D); n = m + 2; nrel = 0; relbad = 0
    for A, X in relations(n): nrel += 1; relbad += not rel_ok(chi, A, X)
    notface = [Ft for Ft in fam if not is_face_om(chi, n, Ft)]
    nfaces = sum(is_face_om(chi, n, Ft) for Ft in itertools.combinations(range(m), 3))
    # faces by signs = lower face at some time (weak rule M) for every corner triangle
    ts = sorted(T.values()); samples = [ts[0] - 1] + [(ts[i] + ts[i+1]) / 2 for i in range(len(ts) - 1)] + [ts[-1] + 1]
    import bisect
    mism = 0
    for Ft in itertools.combinations(range(m), 3):
        lo, hi = None, None; ok = True      # allowed interval of time from M
        for w in range(m):
            if w in Ft: continue
            Q, st = need_state(Ft, w)
            if D[Q] == st: lo = T[Q] if lo is None else max(lo, T[Q])       # needs t > T
            else: hi = T[Q] if hi is None else min(hi, T[Q])               # needs t < T
        weak = (lo is None or hi is None or lo < hi)
        mism += weak != is_face_om(chi, n, Ft)
    shared = sum(len(set(a) & set(b)) >= 2 for a, b in itertools.combinations(fam, 2))
    print(f"[stored times: {len(set(T.values()))} different values for {len(T)} quadruples; equal times among quadruples with three common corners: {ties3}] " f"{fn.split('/')[-1]}: m={m} members={len(fam)} | member conditions wrong under (stored dir 1 = my D +1): {res[1]}, under (stored dir 1 = my D -1): {res[-1]} -> convention {conv:+d}"
          f" | five-sets against R5: {r5bad} of {len(list(itertools.combinations(range(m),5)))} | relations violated: {relbad} of {nrel} | members not a face: {len(notface)} | corner triangles that are faces: {nfaces}, face-by-signs differs from weak rule M on {mism} triangles | member pairs sharing an edge: {shared}", flush=True)
