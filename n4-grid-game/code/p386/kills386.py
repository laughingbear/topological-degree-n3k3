"""P386 kills: identity, L1 lemmas, fractional packing vs nu_4 on the P384 kill family.  usage: python3 kills386.py KILLS.json LOG"""
import sys, os, json, collections
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'p385')); sys.path.insert(0, os.path.join(HERE, '..', 'p378'))
import face385 as F, book386 as B
W = F.W
kf, logf = sys.argv[1:3]; log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
seen = set(); tal = collections.Counter(); TIX = {}
for row in json.load(open(kf))['kept']:
    key = tuple(row['chi'])
    if key in seen: continue
    seen.add(key); N = row['N']; tix = TIX.setdefault(N, W.tix_of(N))
    fc = F.Face(np.array(row['chi'], dtype=np.int8), N, tix)
    r = B.analyse(fc)
    structs = [s for s in fc.structures(4) if s[1] <= -2]
    nu4 = fc.pack(structs, 'count', -2)[0]
    fn = sorted({m for s in structs for m in s[2]}); fi = {m: i for i, m in enumerate(fn)}
    M = lil_matrix((len(fn), len(structs)))
    for j, s in enumerate(structs):
        for m in s[2]: M[fi[m], j] = 1
    lp = linprog(-np.ones(len(structs)), A_ub=M.tocsr(), b_ub=np.ones(len(fn)), bounds=(0, 1), method='highs'); frac = -lp.fun
    sinks = r['nc'][1] + 2 * r['nc'][0] - sum(r['eR']) + 1
    tal['states'] += 1; tal['ident_ok'] += r['ident_ok']; tal['frac4 == nu4'] += abs(frac - nu4) < 1e-9; tal['U0 <= 2 nu4'] += fc.U0 <= 2 * nu4
    tal['n3iso <= sinks + 1'] += r['n3iso'] <= sinks + 1
    log.write('U0 %d n3 %d n3iso %d n1 %d n0 %d eR %s sinks %d nu4 %d frac4 %.3f L1 %s L1p %s\n' % (fc.U0, r['nc'][3], r['n3iso'], r['nc'][1], r['nc'][0], r['eR'], sinks, nu4, frac, r['L1'], r['L1p']))
log.write(json.dumps(dict(tal)) + '\n'); log.close(); print(dict(tal))
