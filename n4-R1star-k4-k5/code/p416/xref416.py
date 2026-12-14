"""P416 NOTE 4 (17:14 PT): Phi_H on the 5 kill candidates with the batch-17 referee's OWN code (core17 + phiH.c), and cell comparison
with edgecore.  usage: python p416/xref416.py   (cwd work/)"""
import sys, os, json
W = os.getcwd(); C = os.path.join(W, 'p416/ref17/referee-batch17-2026-12-12/code')
sys.path.insert(0, C); sys.path.insert(0, os.path.join(W, 'p413'))
import core17
from core17 import Chi, crossing, H_cells, phiH_exact, thmC_G
from fractions import Fraction as Fr
from edgecore import structure
L = open('p416/out/xref416.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); L.write(s + '\n'); L.flush()
log('# command: python p416/xref416.py   (cwd work/)   referee code from referee-batch17-2026-12-12.zip (3b8916ec...5584)')
os.chdir(C)   # phiH_exact calls the compiled binary by name relative to its folder
def ref_phiH(G):
    chi = Chi.from_G(G); H, arcs = crossing(chi); cells = H_cells(chi, H)
    v, eta, nodes = phiH_exact(H, cells)
    return v, H, cells
G = thmC_G(4); v, H, cells = ref_phiH(G); log('control Theorem C k = 4: referee Phi_H', v, 'U', len(H), '(expect 16)')
V = json.load(open(os.path.join(W, 'p416/out/kill416_candidates.json')))
for n, rec in enumerate(V):
    G = [tuple(Fr(int(x)) for x in row) for row in rec['g']]
    v, H, cells = ref_phiH(G)
    pos, H2, cyc = structure(G)
    refH = {tuple(sorted(S)): None for S in H}; ecH = {tuple(sorted(S)) for S in H2}
    refcells = sorted(sorted(tuple(sorted(S)) for S in c) for T, c in cells)
    log('candidate %d: referee U %d, H-cells %d (sizes %s), referee Phi_H %d | crossing sets equal to edgecore: %s'
        % (n, len(H), len(cells), [len(c) for T, c in cells], v, set(refH) == ecH))
    if n == 0:
        log('  referee H-cells (cyclic order): ' + '; '.join('[' + ' '.join(''.join(map(str, sorted(S))) for S in c) + ']' for T, c in cells))
log('done')
