
"""P417: (1) search for real vectors with a given uniform chirotope (gradient search on the hinge loss of -chi*det, as in the referee's
item9_chiro.realise_numeric; every found realisation is rechecked exactly in Fractions);  (2) for a mode (S / E / D / X) and threshold t,
take the bb417 witness eta and decide EXACTLY with the referee's realise17 whether it is a height pattern on that realisation.
usage: python realise_chi417.py N CHISTRING MODE t LOG [tries]"""
import sys, os, json, itertools
MY = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, MY); sys.path.insert(0, os.path.join(MY, '..', 'ref17'))
import bblib417, realise17
from core17 import Chi, crossing
from fractions import Fraction as Fr
import numpy as np
N, s, MODE, t, LOGP = int(sys.argv[1]), sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5]; TRIES = int(sys.argv[6]) if len(sys.argv) > 6 else 300
out = open(LOGP, 'w')
def P(*a): x = ' '.join(map(str, a)); print(x, flush=True); out.write(x + '\n'); out.flush()
P('# cmd: ' + ' '.join(sys.argv))
TR = list(itertools.combinations(range(N), 3)); chi = [1 if c == '+' else -1 for c in s]
def realise_numeric(chi, tries):
    sg = np.array(chi, dtype=float); idx = np.array(TR)
    for tt in range(tries):
        X = np.random.default_rng(417000 + tt).normal(size=(N, 3)); X /= np.linalg.norm(X, axis=1)[:, None]
        for it in range(6000):
            A = X[idx[:, 0]]; B = X[idx[:, 1]]; Cc = X[idx[:, 2]]
            d = np.einsum('ij,ij->i', A, np.cross(B, Cc)); viol = sg * d < 0.02
            if not viol.any():
                G = [tuple(Fr(float(z)) for z in r) for r in X]; C = Chi.from_G(G)
                if [C.tab[t_] for t_ in TR] == list(chi): return G, tt, it
                break
            gA = np.cross(B, Cc); gB = np.cross(Cc, A); gC = np.cross(A, B)
            grad = np.zeros_like(X); w = (sg * viol)[:, None]
            np.add.at(grad, idx[:, 0], w * gA); np.add.at(grad, idx[:, 1], w * gB); np.add.at(grad, idx[:, 2], w * gC)
            X += 0.05 * grad; X /= np.linalg.norm(X, axis=1)[:, None]
    return None, tries, 0
G, tt, it = realise_numeric(chi, TRIES)
if G is None:
    P('chirotope: NO realisation found in %d random starts (this proves nothing: realisability undecided)' % TRIES); sys.exit(0)
P('chirotope REALISED (try %d, %d iterations); every triple sign rechecked exactly. g (hex floats):' % (tt, it))
P(json.dumps([[float(z).hex() for z in r] for r in G]))
a, eta, nodes = bblib417.bb(N, s, MODE, t)
P('bb417 mode %s t %d: %s (witness verified on every cell)' % (MODE, t, a))
if a == 'YES':
    st, cert = realise17.realisable(G, eta)
    P('witness eta as a height pattern on this realisation (all %d positive 4-sets): %s' % (len(eta), st))
    if st == 'no': P('   Gordan certificate with %d weights: %s' % (len(cert), {''.join(map(str, S)): str(v) for S, v in cert.items()}))
    H, _ = crossing(Chi.from_G(G))
