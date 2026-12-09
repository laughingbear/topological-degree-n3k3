# P317 step 1: tetrahedron lemma in CHIROTOPE form on one 6-set {a<b<c<d<J<K} (all base T + column edge are order-isomorphic to this).
# Enumerate all 2^15 sign maps satisfying the 3-term GP relations of the 6-set (same relation as p296_lib.Window) and test
#   pi(bcd) - pi(acd) + pi(abd) - pi(abc) = -chi(abcd) * ([-K in T] - [-J in T]),
# pi(u,v,w) = chi(v,w,J,K) if {u,v,w,J,K} is a uniform circuit (cell (v,w,J,K) is a sink seen from u) else 0;
# [-X in T] = 1 iff X substituted for each vertex of T gives -chi(T).
import itertools
pts = list(range(6)); a, b, c, d, J, K = pts; S4 = list(itertools.combinations(pts, 4)); ix = {s: i for i, s in enumerate(S4)}
def psign(t): return 1 if sum(1 for x in range(len(t)) for y in range(x+1, len(t)) if t[x] > t[y]) % 2 == 0 else -1
rel = []
for sig in itertools.combinations(pts, 2):
    r = [x for x in pts if x not in sig]; p, q, s, t = r
    rel.append([(sig+(p,q), sig+(s,t)), (sig+(p,s), sig+(q,t)), (sig+(p,t), sig+(q,s))])
tot = ok = bad = nz = 0
for bits in itertools.product((1, -1), repeat=15):
    chi = lambda t: bits[ix[tuple(sorted(t))]] * psign(t)
    good = True
    for R in rel:
        t1 = chi(R[0][0])*chi(R[0][1]); t2 = -chi(R[1][0])*chi(R[1][1]); t3 = chi(R[2][0])*chi(R[2][1])
        if t1 == t2 == t3: good = False; break
    if not good: continue
    tot += 1
    def pi(u, v, w):
        g = chi((v, w, J, K)); G = (v, w, J, K)
        return g if all(chi(G[:m] + (u,) + G[m+1:]) == -g for m in range(4)) else 0
    def inT(X):
        o = chi((a, b, c, d)); T = (a, b, c, d); return int(all(chi(T[:m] + (X,) + T[m+1:]) == -o for m in range(4)))
    lhs = pi(b, c, d) - pi(a, c, d) + pi(a, b, d) - pi(a, b, c); rhs = -chi((a, b, c, d)) * (inT(K) - inT(J))
    nz += rhs != 0
    if lhs == rhs: ok += 1
    else: bad += 1
print(f"chirotopes on the 6-set: {tot}; lemma holds on {ok}, fails on {bad}; nonzero right sides {nz}")
