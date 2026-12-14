"""For each certificate path: the reviewed parity LP (item3_game_vs_lp.parity_lp, HiGHS) minus k^2, next to the game.
Proposition R route: game >= LP - k^2 always; a path with game > 0 kills 'game <= 0' but says nothing about LP - k^2 <= 0.
usage: python3 kill_lp.py PKG CERT.json LOG"""
import sys, os, json, itertools
from fractions import Fraction as Fr
PKG, CERT, LOGF = sys.argv[1], sys.argv[2], sys.argv[3]
sys.path.insert(0, os.path.join(PKG, 'code', 'ref10'))
import rlib10 as RL, item3_game_vs_lp as I
F = open(LOGF, 'w')
for i, c in enumerate(json.load(open(CERT))['certs']):
    chi = RL.Chi.from_coords([[Fr(x) for x in p] for p in c['g']]); G = I.build(chi); G['chi'] = chi; k = G['k']
    lp = I.parity_lp(G); A = I.abstract(G); g = I.game_dp(A, k, *I.load_tables(os.path.join(PKG, 'code', 'ref10')))
    s = 'cert %d: k %d game %s  parity LP %.6f  LP - k^2 %.6f' % (i, k, g, lp, lp - k * k)
    print(s); F.write(s + '\n')
