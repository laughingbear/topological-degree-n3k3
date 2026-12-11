"""A2: own SAT encoder for the chirotope relaxation of C(V,4): maximise deg subject to q >= Q.
Relaxation: chi: 4-subsets -> {+,-} satisfying the 3-term Grassmann-Pluecker sign condition on every 6-subset
(for every 6-set and every ordered choice of 2 'fixed' elements a,b and the remaining c<d<e<f:
 the three products chi(abcd)chi(abef), chi(abce)chi(abdf), chi(abcf)chi(abde) are NOT of the pattern (+,-,+) or (-,+,-)
 up to the signs of the relation  P1 - P2 + P3 = 0 => (P1, -P2, P3) not all equal).
Facet sign s_G = chi(i,i+1,j,j+1) in that order; deg = signed number of facets G not containing 0 whose cone contains -C_0:
-C_0 in cone(a,b,c,d) (a<b<c<d) <=> chi(abcd) = sigma, chi(0bcd) = -sigma, chi(0acd) = sigma, chi(0abd) = -sigma, chi(0abc) = sigma
(positive dependence of the 5 points, Cramer signs).  usage: python3 -I sat_frontier.py V Qlist... """
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import facets
V = int(sys.argv[1]); Qs = [int(q) for q in sys.argv[2:]]
var = {S: i + 1 for i, S in enumerate(itertools.combinations(range(V), 4))}
def chi(t):
    """literal for chi of the ORDERED 4-tuple t (sign = parity of the permutation to sorted order)."""
    inv = sum(1 for x in range(4) for y in range(x + 1, 4) if t[x] > t[y]); v = var[tuple(sorted(t))]
    return v if inv % 2 == 0 else -v
nv = len(var); clauses = []
def newvar():
    global nv; nv += 1; return nv
# GP relations: for each 6-set and each pair {a,b} subset: remaining c<d<e<f
for six in itertools.combinations(range(V), 6):
    for a, b in itertools.combinations(six, 2):
        c, d, e, f = [x for x in six if x not in (a, b)]
        P = [(chi((a, b, c, d)), chi((a, b, e, f))), (chi((a, b, c, e)), chi((a, b, d, f))), (chi((a, b, c, f)), chi((a, b, d, e)))]
        # forbid: P1=+, P2=-, P3=+ and P1=-, P2=+, P3=-, where Pk = + iff the two literals are equal.
        # P1=+ & P2=- & P3=+ : (x1=y1) & (x2!=y2) & (x3=y3): expand into clauses over the 2^... assignments -> use aux equality vars
        eqs = []
        for x, y in P:
            z = newvar(); clauses += [[-z, -x, y], [-z, x, -y], [z, x, y], [z, -x, -y]]; eqs.append(z)
        clauses.append([-eqs[0], eqs[1], -eqs[2]]); clauses.append([eqs[0], -eqs[1], eqs[2]])
F = facets(V); negs = []; pos_lits = []; neg_lits = []
for G in F:
    g = chi(G); negs.append(-g)
    if 0 in G: continue
    a, b, c, d = sorted(G)
    # with sigma = sign of chi(abcd) (sorted); s_G = chi(G) in facet order; the facet order (i,i+1,j,j+1) is sorted except for wrap-around
    pat = [chi((0, b, c, d)), -chi((0, a, c, d)), chi((0, a, b, d)), -chi((0, a, b, c))]   # all must equal -chi(abcd) for -C_0 in cone
    inside = newvar()      # inside <=> -C_0 in cone(G)
    sorted_lit = chi((a, b, c, d))
    # inside <=> all pat_k == -sorted_lit
    for p in pat: clauses += [[-inside, -p, -sorted_lit], [-inside, p, sorted_lit]]
    big = [inside]
    # if not inside then some pat_k == sorted_lit: encode with aux
    ors = []
    for p in pat:
        z = newvar(); clauses += [[-z, p, -sorted_lit], [-z, -p, sorted_lit], [z, p, sorted_lit], [z, -p, -sorted_lit]]; ors.append(z)   # z <=> p == sorted_lit
    clauses.append([inside] + ors)
    Pv = newvar(); Nv = newvar()      # positive / negative contribution
    clauses += [[-Pv, inside], [-Pv, g], [Pv, -inside, -g], [-Nv, inside], [-Nv, -g], [Nv, -inside, g]]
    pos_lits.append(Pv); neg_lits.append(Nv)
clauses.append([var[(0, 1, 2, 3)]])    # symmetry fix
base_top = nv
def maxdeg(Q):
    global nv
    cl = list(clauses); top = base_top
    if Q > 0:
        enc = CardEnc.atleast(negs, bound=Q, top_id=top, encoding=EncType.totalizer); cl += enc.clauses; top = max(top, enc.nv)
    lo, hi = -1, len(pos_lits); best = None   # find max T with deg >= T SAT (deg = #P - #N >= T <=> #P + #(not N) >= T + len)
    T = 0
    while True:
        obj = pos_lits + [-x for x in neg_lits]
        enc = CardEnc.atleast(obj, bound=T + len(neg_lits), top_id=top, encoding=EncType.totalizer)
        s = Cadical153(bootstrap_with=cl + enc.clauses); r = s.solve(); s.delete()
        if r: best = T; T += 1
        else:
            if best is not None: break
            T -= 1
            if T < -3: break
    return best
t0 = time.time(); out = []
for Q in Qs:
    d = maxdeg(Q); out.append((Q, d)); print(f"V={V} Q={Q}: max deg = {d}  [{time.time()-t0:.0f}s]", flush=True)
print("FRONTIER", V, out)
