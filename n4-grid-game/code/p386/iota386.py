"""P386 (6, exploratory): is the signed crossing total sum_H iota a global invariant?  usage: python3 iota386.py STATES.json LOG [every]"""
import sys, os, json, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p385')); sys.path.insert(0, os.path.join(HERE, '..', 'p378'))
import face385 as F
W = F.W; I = F.I
st, logf = sys.argv[1:3]; every = int(sys.argv[3]) if len(sys.argv) > 3 else 1
log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
tal = collections.Counter(); TIX = {}
for j, row in enumerate(json.load(open(st))['kept']):
    if j % every: continue
    N = row['N']; tix = TIX.setdefault(N, W.tix_of(N))
    chi = W.FastChi(N, np.array(row['chi'], dtype=np.int8), tix); G = I.build(chi)
    tot = sum(G['H'].values()); nH = len(G['H'])
    # endpoint data: chi of the first and last triples
    fc = F.Face(np.array(row['chi'], dtype=np.int8), N, tix)
    tal[(G['k'], int(tot))] += 1; tal[('nH mod 2', G['k'], nH % 2)] += 1
    tal[('U0 - sum iota - k mod 2', (int(fc.U0) - int(tot) - G['k']) % 2)] += 1
log.write(json.dumps(sorted((str(k), v) for k, v in tal.items())) + '\n'); log.close(); print(sorted((str(k), v) for k, v in tal.items()))
