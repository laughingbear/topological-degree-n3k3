"""P364 local analysis of a parity face: roles of the facets on its cycle and the local excess function
e_f(z) = max { sigma_tile(x) - nominal : x in the face polytope (box + all cyclic 4-term relations of this cycle), x_shared = z },
sigma_tile = sum of iota*x over the crossing tile pairs of the face (singletons of a window are treated as shared, not counted)."""
import numpy as np, itertools
from scipy.optimize import linprog
from f5lib import cycle_of
def roles(g, a, b, pairs):
    T = (a-1, a, a+1, b-1, b, b+1); pos = {x: u for u, x in enumerate(T)}; win = (b - a == 3)
    cyc = cycle_of(g, T); out = []
    tile = {(a, b), (a, b+1), (a+1, b), (a+1, b+1)}
    for F in cyc:
        uv = tuple(sorted(pos[x] for x in T if not (F >> x) & 1))
        if F in pairs:
            ij = pairs[F][0]; r = 'tile' if ij in tile else 'single'
        elif not win and uv == (0, 1): r = 'X+'
        elif not win and uv == (1, 2): r = 'X-'
        elif not win and uv == (3, 4): r = 'Y+'
        elif not win and uv == (4, 5): r = 'Y-'
        elif win and uv == (1, 2): r = 'X-'      # {a-1} u Delta_{a+3} = X(s-1, s+1), shared with block (s-1, s+1)
        elif win and uv == (3, 4): r = 'Y+'      # Delta_a u {a+4} = Y(s, s+1), shared with block (s, s+2)
        else: r = 'priv'
        out.append(dict(F=F, uv=uv, role=r, iota=(pairs[F][1] if F in pairs else 0)))
    return out
def excess(rl, z):
    """z: dict role-name -> value for shared facets (X+,X-,Y+,Y-,single...).  Returns max sigma_tile - nominal."""
    m = len(rl); c = np.zeros(m); bounds = []
    ntile = sum(r['role'] == 'tile' for r in rl)
    for t, r in enumerate(rl):
        if r['role'] == 'tile': c[t] = -r['iota']
        key = r['role'] if r['role'] != 'single' else ('single', r['F'])
        if key in z: bounds.append((z[key], z[key]))
        else: bounds.append((-1, 1))
    A = []
    for sub in itertools.combinations(range(m), 4):
        row = np.zeros(m)
        for p, t in enumerate(sub): row[t] = (-1) ** p
        A.append(row); A.append(-row)
    res = linprog(c, A_ub=np.array(A) if A else None, b_ub=2 * np.ones(len(A)) if A else None, bounds=bounds, method='highs')
    if res.status != 0: return None
    return -res.fun - 2
