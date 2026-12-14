"""P422 (e): P421's (P_pack) counterexample, own check.  usage: python p420/e422.py   (cwd work/)"""
import sys, itertools; sys.path.insert(0, 'p420'); sys.path.insert(0, 'p413')
from lib420 import Chi, structure, rows_of, lp_bound, packing, gadgets
from edgecore import det3
L = open('p420/out/e422.log', 'w')
def log(*a): s = ' '.join(map(str, a)); print(s, flush=True); L.write(s + '\n')
log('# command: python p420/e422.py   (cwd work/)')
chi = '+-+-+-+-+-+-++-+-+--++-++-+--+++--++-+-+--+-+-++--+--+-++---++--+-+-+-+-+-++-+-+-++-+-+-+--+-+-+--+-+-+-+-++-+-+--+-+-+-'
g = [(-742743, -49146, -667770), (311083, -221954, 924101), (372720, 661260, -651010), (-208003, -752500, 624883), (-338009, 790294, -511064),
     (545778, -684627, 483129), (-716832, 472818, -512440), (789615, -128608, 599974), (190313, 472542, -860515), (-372702, -566121, 735255)]
N = 10; T = list(itertools.combinations(range(N), 3))
mine = ''.join('+' if det3(g[a], g[b], g[c]) > 0 else '-' for a, b, c in T)
log('realisation: chirotope of the integer vectors (exact) equals the logged string: %s' % (mine == chi))
m = 0
for (a, b, c), ch in zip(T, chi):
    if ch == '-': m |= 1 << (c * (c - 1) * (c - 2) // 6 + b * (b - 1) // 2 + a)
pos, H, cells = structure(Chi(N, m)); R = rows_of(cells)
tab = sorted((S[1], S[3]) for S in H)
log('U %d, positive 4-sets %d, cells %d; crossing pairs: %s' % (len(H), len(pos), len(cells), tab))
log('checkerboard (j - i even) pairs present: %d of 16; others: %s' % (sum((j - i) % 2 == 0 for i, j in tab), [p for p in tab if (p[1] - p[0]) % 2]))
G = gadgets(H, cells, R); nA = sum(1 for cs, rws in G if len(rws) == 1); log('gadgets: %d (A %d, B %d)' % (len(G), nA, len(G) - nA))
b, f = lp_bound(N, pos, H, cells, R); log('exact LP certificate bound %s (LP float %.6f); B(9) = 16' % (b, f))
