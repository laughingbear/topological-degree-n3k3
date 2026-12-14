"""Thin wrapper around the REVIEWED batch-10 DP (code/ref10, used only as an oracle) -- pkg path from env PKG14 or argument."""
import os, sys, itertools
def setup(pkg):
    sys.path.insert(0, os.path.join(pkg, 'code', 'ref10'))
    import rlib10 as L, item3_game_vs_lp as I
    bt, wt = I.load_tables(os.path.join(pkg, 'code', 'ref10'))
    return L, I, bt, wt
def reviewed_game(C, L, I, bt, wt):
    N = C.shape[0]
    t = {tr: int(C[tr]) for tr in itertools.combinations(range(N), 3)}
    chi = L.Chi(N, t); G = I.build(chi); G['chi'] = chi; A = I.abstract(G)
    return int(I.game_dp(A, G['k'], bt, wt)), A
