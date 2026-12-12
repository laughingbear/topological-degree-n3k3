"""P364: local types of the parity faces.  For a parity face T(a,b) (a odd, b even) with t_u = (a-1,a,a+1,b-1,b,b+1)[u], its cycle is a
cyclic sequence of edges uv (the facet E u {t_u,t_v}).  Edge classes:
  H   : tile pair or singleton (crossing pair)
  X+  : t0t1 (block) = {a+1} u Delta_b, shared with face (s+1,t);  X- : t1t2 = {a-1} u Delta_b, shared with face (s-1,t)
  Y+  : t3t4 = Delta_a u {b+1}, shared with (s,t+1);              Y- : t4t5 = Delta_a u {b-1}, shared with (s,t-1)
  for windows: 12 = {a-1} u Delta_{a+3} = X(s-1,s+1) (shared with block (s-1,s+1)); 34 = Delta_a u {a+4} = Y(s,s+1) (shared with block (s,s+2)).
  everything else is private to the face within the parity family.
type key = (window?, cyclic edge list normalised by rotation/reflection, iota signs on the H edges along that order)."""
import numpy as np, itertools
from f5lib import cycle_of
def face_type(g, a, b, pairs):
    T = (a-1, a, a+1, b-1, b, b+1); pos = {x: u for u, x in enumerate(T)}
    cyc = cycle_of(g, T); m = len(cyc); full = (1 << len(g)) - 1
    edges = []
    for F in cyc:
        uv = tuple(sorted(pos[x] for x in T if not (F >> x) & 1))
        if F in pairs: edges.append((uv, pairs[F][1]))
        else: edges.append((uv, 0))
    return edges
def normalise(edges):
    """canonical rotation/reflection with a global iota sign flip allowed."""
    m = len(edges); best = None
    for flip in (1, -1):
        for refl in (False, True):
            e = edges[::-1] if refl else edges
            for r in range(m):
                c = tuple((uv, flip*s) for uv, s in (e[r:] + e[:r]))
                if best is None or c < best: best = c
    return best
