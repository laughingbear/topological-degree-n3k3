"""Item 5 (OWN driver; reviewed DP and tables as oracle): the no-go mutation of CLAIMS 5.
On each game-1 path (and the game-2/3 paths) list the blocks with NO port on their cycle, by type c; mutate m of the c in {2, 4}
ones to c = 3 in the abstract data (key (3, no ports, nothing priced) must exist in the block table), recompute the reviewed
game DP, and record game - (game before) for every choice of m blocks (all subsets for m <= 3, capped).
usage: python code/item5_mutation.py FILE ...     (from the zip root)"""
import sys, os, itertools, copy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib15 import *
log = logger(os.path.join(ROOT, 'out', 'item5_mutation.log'))
log('# command: python code/item5_mutation.py ' + ' '.join(sys.argv[1:]))
RL, I, bt, wt = oracle()
log('block table key (c=3, ports on cycle = {}, priced = {}) present: %s, value %s; (2,{},{}) %s; (4,{},{}) %s'
    % ((3, frozenset(), frozenset()) in bt, bt.get((3, frozenset(), frozenset())), bt.get((2, frozenset(), frozenset())), bt.get((4, frozenset(), frozenset()))))
for fn in sys.argv[1:]:
    G, _ = load_path(os.path.join(ROOT, fn)); N = len(G); k = (N - 2) // 2
    t, _ = chirotope(G); g0, A = game_oracle(t, N)
    pf = {f: fa['c'] for f, fa in A.items() if fa['kind'] == 'B' and not fa['ports']}
    cand = sorted(f for f, c in pf.items() if c in (2, 4))
    nm = lambda f: '(%d,%d)c%d' % ((f[0] + 1) // 2, f[1] // 2, A[f]['c'])
    log('== %s: k %d, game %d; port-free blocks by type %s; mutable (B2/B4): %s'
        % (fn, k, g0, dict(sorted(__import__('collections').Counter(pf.values()).items())), [nm(f) for f in cand]))
    for m in (1, 2, 3):
        if m > len(cand): break
        incs = {}
        subsets = list(itertools.combinations(cand, m))[:60]
        for S in subsets:
            B = copy.deepcopy(A)
            for f in S: B[f]['c'] = 3
            g = int(I.game_dp(B, k, bt, wt)); incs[g - g0] = incs.get(g - g0, 0) + 1
        log('   m = %d: %d subsets tried; game increase histogram %s  (claim: always +%d)' % (m, len(subsets), incs, m))
    if cand:
        B = copy.deepcopy(A)
        for f in cand: B[f]['c'] = 3
        g = int(I.game_dp(B, k, bt, wt))
        log('   m = all %d mutable blocks at once: game %d -> %d (increase %d)' % (len(cand), g0, g, g - g0))
