"""Item 2 (OWN): Lemma (L-del).
(a) Exhaustive check over ALL uniform rank-3 chirotopes on 5 labels (2^10 sign vectors filtered by the 3-term Grassmann-Pluecker
    relations; every generic 5-vector configuration has one of them): for both label patterns (arc j before vertex l: labels
    a<b<p<q<r; arc j after: p<q<r<c<d), at most two of the three pairs are positive, and when two are, the iota relations hold.
(b) The same on real random paths and on the 600 sample paths, with exact determinants, counting also the cases in which EXACTLY ONE
    of the three pairs crosses for an arc j that is neither a path end nor next to the triangle (these contribute +-1 to D_l and are
    not covered by the lemma's 'two cross' case).
usage: python3 item2_ldel.py RUN_DIR LOG"""
import sys, os, itertools, random, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core17 import *
RUN = sys.argv[1]; out = open(sys.argv[2], 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()

def gp_ok(N, tab):
    def ch(a, b, c): return Chi(N, tab)(a, b, c)
    C = Chi(N, tab)
    for x in range(N):
        others = [y for y in range(N) if y != x]
        for y1, y2, y3, y4 in itertools.combinations(others, 4):
            t = {C(x, y1, y2) * C(x, y3, y4), -C(x, y1, y3) * C(x, y2, y4), C(x, y1, y4) * C(x, y2, y3)}
            if len(t) == 1: return False
    return True

trip = list(itertools.combinations(range(5), 3))
chis = []
for mask in range(1 << 10):
    tab = {t: (1 if mask >> q & 1 else -1) for q, t in enumerate(trip)}
    if gp_ok(5, tab): chis.append(Chi(5, tab))
P('(a) uniform rank-3 chirotopes on 5 labels: %d of 1024 sign vectors satisfy the 3-term GP relations' % len(chis))
def iota(ch, S, i_lab):
    """iota of the positive 4-set S with 'i' vertex label i_lab (the second label of the first domino): -chi(S[1], S[2], S[3])"""
    return -ch(S[1], S[2], S[3])
bad = 0; hist = {}
for ch in chis:
    # case A: arc j before vertex l: a=0,b=1 (arc j), p=2,q=3,r=4 (vertices l-1, l, l+1); pairs (j,l)=(0,1,2,3), (j,l+1)=(0,1,3,4), (j,ch)=(0,1,2,4)
    # case B: arc j after: p=0,q=1,r=2 (l-1,l,l+1), c=3,d=4; pairs (l,j)=(0,1,3,4), (l+1,j)=(1,2,3,4), (ch,j)=(0,2,3,4)
    for case, (S1, S2, S3) in (('A', ((0, 1, 2, 3), (0, 1, 3, 4), (0, 1, 2, 4))), ('B', ((0, 1, 3, 4), (1, 2, 3, 4), (0, 2, 3, 4)))):
        cr = tuple(bool(ch.sigma(S)) for S in (S1, S2, S3)); hist[(case, cr)] = hist.get((case, cr), 0) + 1
        npos = sum(1 for S in itertools.combinations(range(5), 4) if ch.sigma(S))
        if npos not in (0, 2): bad += 1
        if sum(cr) == 3: bad += 1
        io = [-ch.sigma(S) if ch.sigma(S) else 0 for S in (S1, S2, S3)]
        if cr[0] and cr[1] and io[0] != -io[1]: bad += 1
        if cr[0] and cr[2] and io[0] != io[2]: bad += 1
        if cr[1] and cr[2] and io[1] != io[2]: bad += 1
P('    violations of (count: 0 or 2 positive 4-subsets per 5-set; <= 2 of the three pairs) or (signs): %d' % bad)
P('    pattern histogram (case, which of (j,l),(j,l+1),(j,ch) cross): %s' % dict(sorted(hist.items())))

def ldel_path(G):
    chi = Chi.from_G(G); N = len(G); n = N - 1; cases = bad = one_int = one_any = 0
    for l in range(1, n):
        for j in list(range(1, l - 1)) + list(range(l + 3, n + 1)):
            dom = (j - 1, j)
            S1 = tuple(sorted(dom + (l - 1, l))); S2 = tuple(sorted(dom + (l, l + 1))); S3 = tuple(sorted(dom + (l - 1, l + 1)))
            s = [chi.sigma(S) for S in (S1, S2, S3)]; cr = [x != 0 for x in s]; io = [-x for x in s]; cases += 1
            if sum(cr) == 3: bad += 1
            if cr[0] and cr[1] and io[0] != -io[1]: bad += 1
            if cr[0] and cr[2] and io[0] != io[2]: bad += 1
            if cr[1] and cr[2] and io[1] != io[2]: bad += 1
            if sum(cr) == 1:
                one_any += 1
                if j not in (1, n): one_int += 1
    return cases, bad, one_any, one_int
rng = random.Random(1717)
tot = [0, 0, 0, 0]
for N in range(6, 13):
    for t in range(60):
        r = ldel_path(random_G(N, rng)); tot = [a + b for a, b in zip(tot, r)]
P('(b) random paths N = 6..12 (420): cases %d, violations %d; exactly one of three crossing: %d cases, of which %d at an arc j that is not a path end'
  % tuple(tot))
tot = [0, 0, 0, 0]
for src, k in (('p407', 4), ('p407', 5), ('p408', 4), ('p408', 5), ('p408', 6)):
    for d in load_list(os.path.join(RUN, '%s/out/samples%s_k%d.json' % (src, src[1:], k))):
        r = ldel_path(parse_g(d['g'])); tot = [a + b for a, b in zip(tot, r)]
P('    600 sample paths: cases %d, violations %d; exactly one crossing: %d, of which %d at non-end arcs' % tuple(tot))
