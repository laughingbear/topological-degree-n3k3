"""Stand-alone check of a certificate file (decimal-string coordinates): exact signs, own exact game (two elimination orders),
the reviewed DP (oracle), reversal invariance, U0, iso B3 and the end laws.
usage: python3 kill_check_cert.py PKG CERT.json LOG"""
import sys, os, json, itertools
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import ownlib as O, endlaws as E, oracle
PKG, CERT, LOGF = sys.argv[1], sys.argv[2], sys.argv[3]; F = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); F.write(s + '\n')
log('# command: python3 kill_check_cert.py ' + ' '.join(sys.argv[1:]))
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
L, I, bt0, wt0 = oracle.setup(PKG)
for i, c in enumerate(json.load(open(CERT))['certs']):
    C = O.chi_from_coords([[Fr(x) for x in p] for p in c['g']])
    assert C is not None, 'a zero determinant'
    S = O.State(C); g1 = O.game(S, bt, wt); g2 = O.game(S, bt, wt, order='col'); u = O.U0(S, bt, wt)
    rg = oracle.reviewed_game(C, L, I, bt0, wt0)[0]
    rev = [(O.game(O.State(O.reverse_chi(C, e)), bt, wt)) for e in (1, -1)]
    Lw = E.laws(S, bt, wt)
    log('cert %d: N %d k %d, %d exact determinants, none zero; game own(row) %d own(col) %d reviewed %d; reversed %s; U0 %d; iso %s; (L_iso) %d D (%s, %s) X (%s, %s)'
        % (i, C.shape[0], S.k, C.shape[0] * (C.shape[0] - 1) * (C.shape[0] - 2) // 6, g1, g2, rg, rev, u, Lw['iso'], Lw['Liso'], Lw['D_row'], Lw['D_col'], Lw['X_row'], Lw['X_col']))
