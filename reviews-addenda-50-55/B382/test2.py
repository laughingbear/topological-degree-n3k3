# TEST 2: heights. Blocks of size s, three kinds of heights:
#  kind "all4": block i+1 above EVERY affine function through four earlier points (judge's sufficient condition)
#  kind "low":  block i+1 only just above the affine functions of the LOWER tetrahedra of the earlier points (my exact condition)
#  kind "rand": random heights (control, no tower expected)
import random, itertools, math
from fractions import Fraction
from geo import *
rng = random.Random(3822)

def affine_through(P, h, q):
    """affine function y with y = h at the four points q; returned as callable on a position (Fractions)"""
    import sympy  # only for the exact 4x4 solve
    M = sympy.Matrix([[P[i][0], P[i][1], P[i][2], 1] for i in q])
    co = M.LUsolve(sympy.Matrix([h[i] for i in q]))
    co = [Fraction(int(c.p), int(c.q)) for c in co]
    return lambda x: co[0]*x[0] + co[1]*x[1] + co[2]*x[2] + co[3]

def lower_tets(P, h, S):
    """lower tetrahedra of the points S with heights h, brute force and exact; S sorted list"""
    out = []
    for q in itertools.combinations(S, 4):
        y = affine_through(P, h, q)
        if all(h[p] > y(P[p]) for p in S if p not in q):
            out.append(q)
        else:
            assert all(h[p] != y(P[p]) for p in S if p not in q), "heights not generic"
    return out

def run(n, s, kind):
    P = rand_points(n, 40, rng)
    blocks = [list(range(i, min(i + s, n))) for i in range(0, n, s)]
    while len(blocks[0]) < 4:   # first block needs 4 points to have a tetrahedron; merge
        blocks = [blocks[0] + blocks[1]] + blocks[2:]
    h = {}
    for p in blocks[0]:
        h[p] = Fraction(rng.randint(0, 50))
    V = list(blocks[0])
    for B in blocks[1:]:
        if kind == "rand":
            for p in B: h[p] = Fraction(rng.randint(0, 5000))
        else:
            quads = itertools.combinations(V, 4) if kind == "all4" else lower_tets(P, h, V)
            fs = [affine_through(P, h, q) for q in quads]
            for p in B:
                top = max(f(P[p]) for f in fs)
                h[p] = top + (Fraction(rng.randint(1, 9), 7) if kind == "low" else Fraction(rng.randint(1, 1000)))
        V += B
    T = lower_tets(P, h, list(range(n)))
    used = sorted(set(x for t in T for x in t))
    assert check_triangulation(P, T, range(n))      # division of the whole hull
    # chain: tetrahedra with corners in V_i fill conv(V_i)
    Vi = []; chain = True; unused_inside = True
    prefixes = []
    for B in blocks:
        Vi = Vi + B; prefixes.append(list(Vi))
        if sum(abs(orient(P, *t)) for t in T if max(t) <= Vi[-1]) != vol6_hull(P, Vi): chain = False
    # which points are corners; is every non-corner inside the hull of the EARLIER blocks?
    info = []
    for bi, B in enumerate(blocks[1:], start=1):
        prev = prefixes[bi - 1]
        for p in B:
            inside = vol6_hull(P, prev + [p]) == vol6_hull(P, prev)
            info.append((p in used, inside))
    # line (i)
    tris = triangles_of(T); bad = 0; chk = 0
    blk = {p: bi for bi, B in enumerate(blocks) for p in B}
    for t in tris:
        for a, b in itertools.combinations(t, 2):
            c = [x for x in t if x not in (a, b)][0]
            for bi in range(max(blk[a], blk[b]), blk[c]):
                chk += 1
                if frozenset((a, b)) not in brute_hull(P, prefixes[bi])[1]: bad += 1
    N, mem = max_family(tris)
    nu = len(used); m = len(blocks)
    same = sum(1 for t in mem if len(set(blk[x] for x in t)) < 3)
    E = sum(len(brute_hull(P, prefixes[bi])[1]) for bi in range(m - 1))
    bound = nu * (s - 1) / 2 + math.sqrt(2 * s * nu * E) if chain else None
    return dict(chain=chain, used=nu, info=info, bad=bad, chk=chk, N=N, same=same, bound=bound)

for kind in ("all4", "low", "rand"):
    for (n, s) in ((10, 2), (11, 3), (12, 4), (12, 1)):
        reps = 6
        agg = dict(chain=0, bad=0, chk=0, corner_in=0, corner_out=0, non_in=0, non_out=0, viol=0)
        Ns = []
        for _ in range(reps):
            r = run(n, s, kind)
            agg["chain"] += r["chain"]; agg["bad"] += r["bad"]; agg["chk"] += r["chk"]
            for (u, ins) in r["info"]:
                agg[("corner_" if u else "non_") + ("in" if ins else "out")] += 1
            if r["bound"] is not None and r["N"] > r["bound"]: agg["viol"] += 1
            Ns.append((r["N"], r["used"], r["same"]))
        print(kind, "n=%d s=%d" % (n, s), "chain holds in %d/%d" % (agg["chain"], reps), "| line(i) fails %d of %d" % (agg["bad"], agg["chk"]),
              "| later points: corner&outside %d, corner&inside %d, noncorner&inside %d, noncorner&outside %d" % (agg["corner_out"], agg["corner_in"], agg["non_in"], agg["non_out"]),
              "| (N, corners, members with 2 corners in a block):", Ns, "| bound violated:", agg["viol"])
