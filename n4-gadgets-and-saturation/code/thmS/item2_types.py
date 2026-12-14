"""item2_types.py (OWN): the finite 'type' check behind Theorem S, done abstractly (no N).
A 6-set T = {l1<...<l6} of C_t has type (b, p): b = |T cap B| (B = {0..2t} is an initial segment, so T cap B = {l1..lb}),
p = parities of l1..l6.  Its labels appear in the linear order L as l1, ..., lb, l6, l5, ..., l_{b+1}.  The chirotope of C_t on T,
relabelled l_a -> a, is the chirotope of the six vectors (-1)^{p_a} (1, x_a, x_a^2) with x_a = position of l_a in that order.
eta_S (P433 rule) for a 4-subset S: f(S) = first member of S in that order, b(S) = |S cap {l1..lb}|.
Check 1: for all 7*64 = 448 types, eta lies in Q of the type's chirotope (every row of its cell).
Check 2: for every 4-set type that a domino set {i-1,i,j-1,j} (j >= i+2) can have, if it is positive then eta = iota.
Also prints which types are 'compatible' (realisable as 6-sets of some C_t) -- all are, see the argument in the report."""
import sys, os, itertools, json
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from rlib22 import *

def type_chi(b, par):
    m = len(par)
    order = list(range(b)) + list(range(m - 1, b - 1, -1))        # a in linear order
    x = {a: q for q, a in enumerate(order)}
    G = [[(-1) ** par[a], (-1) ** par[a] * x[a], (-1) ** par[a] * x[a] ** 2] for a in range(m)]
    ch, z = vectors_to_chi(G); assert z == 0
    return ch, x

def eta_of(S, b, par, x):
    bs = sum(1 for a in S if a < b)
    f = min(S, key=lambda a: x[a])
    s = -1 if bs in (1, 2) else 1
    return -((-1) ** par[f]) * s

res = {'types': 0, 'row_fail_types': 0, 'rows_checked': 0, 'cell_len_hist': {}}
for b in range(7):
    for par in itertools.product((0, 1), repeat=6):
        ch, x = type_chi(b, par)
        C = Chiro(6, ch)
        L = len(C.cells.get(tuple(range(6)), []))
        res['cell_len_hist'][L] = res['cell_len_hist'].get(L, 0) + 1
        eta = {S: eta_of(S, b, par, x) for S in C.sig}
        bad = 0
        for _, mem in C.rows():
            res['rows_checked'] += 1
            if abs(eta[mem[0]] - eta[mem[1]] + eta[mem[2]] - eta[mem[3]]) > 2: bad += 1
        res['types'] += 1; res['row_fail_types'] += (bad > 0)
print('6-set types', res)

# domino 4-set types.  Labels i-1 < i < j-1 < j with j >= i+2; parities (p, 1-p, q, 1-q); b(S) by position of the arcs vs B.
dom = []
for p in (0, 1):
    for q in (0, 1):
        for b in range(5):
            # b = 4: j <= 2t ; b = 3: j-1 = 2t (even) ; b = 2: i <= 2t < j-1 ; b = 1: i-1 = 2t (even) ; b = 0: i-1 >= 2t+1
            if b == 3 and q != 0: continue
            if b == 1 and p != 0: continue
            dom.append((b, (p, 1 - p, q, 1 - q)))
out = []
for b, par in dom:
    ch, x = type_chi(b, par)
    C = Chiro(4, ch, cells=False)
    S = (0, 1, 2, 3)
    if S in C.sig:
        iota = -C.sig[S]; e = eta_of(S, b, par, x)
        out.append((b, par, 'positive', 'eta=iota' if e == iota else 'eta=-iota'))
    else:
        out.append((b, par, 'not positive', ''))
for r in out: print('domino type b=%d parities=%s: %s %s' % r)
npos = sum(1 for r in out if r[2] == 'positive'); nok = sum(1 for r in out if r[3] == 'eta=iota')
print('domino 4-set types', len(out), 'positive', npos, 'with eta = iota', nok)
assert res['row_fail_types'] == 0 and npos == nok
print('THEOREM S finite check: PASS')
