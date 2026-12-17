# P496: one-column system on 9 points (heptagon 0..6, J = 7, K = 8), own code from the definitions in ngon.py / size.c.
# Sign variable X[S] (1-based index) for each sorted 4-subset S of 0..8; X true = chi(S) = +1.
# GP (3-term, uniform): for each 6-subset and each pair a<b in it with the others x<y<z<w:
#    not all equal:  chi(abxy)chi(abzw),  -chi(abxz)chi(abyw),  chi(abxw)chi(abyz)
# encoded directly (no auxiliary variables): 16 clauses of 6 literals per relation.
# Sinks: row r = 1..5, G = (r, r+1, J, K); sink(g) iff chi(G) = g and chi(G with entry i replaced in place by 0) = -g, i = 0..3.
import itertools
PTS = list(range(9))
SETS = list(itertools.combinations(PTS, 4))
VAR = {S: i + 1 for i, S in enumerate(SETS)}
NX = len(SETS)  # 126

def perm_sign(t):
    t = list(t); s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
            elif t[i] == t[j]: return 0
    return s

def lit(t):
    """literal that is true iff chi(ordered tuple t) = +1"""
    s = perm_sign(t); assert s != 0
    v = VAR[tuple(sorted(t))]
    return v if s > 0 else -v

def gp_clauses(points=PTS, keep=None):
    """GP clauses for all 6-subsets of `points`; keep(six, vars6) may drop relations (relaxation)."""
    cl = []; nrel = 0
    for six in itertools.combinations(points, 6):
        for a, b in itertools.combinations(six, 2):
            x, y, z, w = [p for p in six if p not in (a, b)]
            # term i is '+' iff (u_i == v_i) with sign flip for the middle term
            T = [(lit((a, b, x, y)), lit((a, b, z, w)), +1),
                 (lit((a, b, x, z)), lit((a, b, y, w)), -1),
                 (lit((a, b, x, w)), lit((a, b, y, z)), +1)]
            if keep is not None and not keep(six, [abs(u) for u, v, c in T] + [abs(v) for u, v, c in T]): continue
            nrel += 1
            for target in (+1, -1):          # forbid all three terms == target
                # term == target  <=>  (u == v) if c*target > 0 else (u != v)
                opts = []
                for u, v, c in T:
                    if c * target > 0: opts.append([(u, v), (-u, -v)])     # u,v both true or both false
                    else: opts.append([(u, -v), (-u, v)])
                for ch in itertools.product(*opts):
                    # forbid the conjunction of the chosen literal pairs
                    cl.append([-l for pr in ch for l in pr])
    return cl, nrel

J, K = 7, 8
def sink_lits(r, Jp=J, Kp=K):
    G = (r, r + 1, Jp, Kp)
    g = lit(G); subs = [lit(G[:i] + (0,) + G[i + 1:]) for i in range(4)]
    return g, subs

_SL = {}
def gain_of(model_sign, Jp=J, Kp=K):
    """model_sign: dict or list, var -> +1/-1"""
    if (Jp, Kp) not in _SL:
        L = []
        for r in range(1, 6):
            g, subs = sink_lits(r, Jp, Kp)
            L.append((abs(g), 1 if g > 0 else -1, [(abs(x), 1 if x > 0 else -1) for x in subs]))
        _SL[Jp, Kp] = L
    tot = 0
    for gv, gs, subs in _SL[Jp, Kp]:
        vg = model_sign[gv] * gs
        for xv, xs in subs:
            if model_sign[xv] * xs != -vg: break
        else: tot += vg
    return tot

HV = [VAR[S] for S in SETS if max(S) <= 6]                       # 35 heptagon signs (lexicographic = rate.c hvars order)
JV = [VAR[S] for S in SETS if 7 in S and 8 not in S]              # 35 J-state signs (rate.c jvars order)
KV = [VAR[S] for S in SETS if 8 in S and 7 not in S]              # 35 K-state signs (same triple order)
JKV = [VAR[S] for S in SETS if 7 in S and 8 in S]                 # 21 joint signs
TRI = [S[:3] for S in SETS if 7 in S and 8 not in S]              # the triples, in state-bit order
