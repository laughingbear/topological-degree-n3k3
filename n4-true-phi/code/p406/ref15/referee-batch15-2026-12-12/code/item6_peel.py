"""Item 6 (OWN driver; reviewed DP as oracle): spot check of the peeling numbers (CLAIMS 6, peel404_k7.log).
For P and its reversal: game(P), U0(P), P' = P minus its first two vectors: game(P'), U0(P'), isolated B3 of P and P',
and which X(1,t) facets of P are shared (on two face cycles).  The exact boundary form says game(P) = min_{x, mu2}[R1 + Gamma(P')],
so with no shared X(1,t), game(P) - game(P') is the row-1 cost R1 (when the optimum of P' is compatible); reported as a difference only.
usage: python code/item6_peel.py FILE ...   (from the zip root)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib15 import *
log = logger(os.path.join(ROOT, 'out', 'item6_peel.log'))
log('# command: python code/item6_peel.py ' + ' '.join(sys.argv[1:]))
RL, I, bt, wt = oracle()
def info(G):
    N = len(G); k = (N - 2) // 2; t, _ = chirotope(G); g, A = game_oracle(t, N); u0 = U0_oracle(A, k)
    iso = sorted(((f[0] + 1) // 2, f[1] // 2) for f, fa in A.items() if fa['kind'] == 'B' and fa['c'] == 3 and all(Q is None for Q in fa['ports'].values()))
    return k, g, u0, iso, A
for fn in sys.argv[1:]:
    G0, _ = load_path(os.path.join(ROOT, fn))
    for end, G in (('g0 end', G0), ('far end (reversed)', reverse_path(G0))):
        k, g, u0, iso, A = info(G); k2, g2, u02, iso2, _ = info(G[2:])
        # shared X(1,t): the Xlo port of B(1,t) as a label in the oracle's abstract data (None if partnerless/not on the cycle)
        shX = [t for t in range(3, k + 1) if A.get((1, 2 * t), {}).get('ports', {}).get('Xlo') is not None]
        log('%s [%s]: k %d game(P) %d U0(P) %d iso %s | P\' (k %d): game %d U0 %d iso %s | shared X(1,t): t in %s | game(P) - game(P\') = %+d'
            % (fn, end, k, g, u0, iso, k2, g2, u02, iso2, shX, g - g2))
