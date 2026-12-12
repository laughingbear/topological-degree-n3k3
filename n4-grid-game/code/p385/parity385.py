"""P385 parity: classify every negative connected structure with odd Delta on the census states that have one.
Prediction from the table facts: Delta is odd only if the structure prices all four ports of a B2 block or both ports of an exception-key
window (the parity of each face's change = number of its priced ports, except those two entries).
usage: python3 parity385.py STATES.json CENSUS_PART_JSONS... -- LOG"""
import sys, os, json, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import face385 as F
W = F.W
args = sys.argv[1:]; i = args.index('--'); stf = args[0]; parts = args[1:i]; logf = args[i + 1]
log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
want = set()
for p in parts:
    for r in json.load(open(p))['rows']:
        if r['odd'] > 0: want.add((r['set'], r['src'], r['idx']))
tal = collections.Counter(); TIX = {}; bad = []
for row in json.load(open(stf))['kept']:
    if (row['set'], row['src'], row['idx']) not in want: continue
    N = row['N']; tix = TIX.setdefault(N, W.tix_of(N))
    fc = F.Face(np.array(row['chi'], dtype=np.int8), N, tix)
    tal['states'] += 1
    for sub, d, nodes, exc in fc.structures(min(len(fc.taus), 14)):
        if d % 2 == 0: continue
        S = [fc.taus[i] for i in sub]
        b2full = 0
        for n in nodes:
            if n[0] == 'B' and fc.A[n[1]]['c'] == 2:
                qs = [Q for Q in fc.A[n[1]]['ports'].values() if Q is not None]
                if len(qs) == 4 and all(Q in S for Q in qs): b2full += 1
        tal['odd'] += 1; tal['odd: exc=%d b2full=%d' % (exc, b2full)] += 1
        if (exc + b2full) % 2 == 0 and len(bad) < 20: bad.append(dict(key=[row['set'], row['src'], row['idx']], d=d, exc=exc, b2full=b2full, size=len(sub)))
log.write(json.dumps(dict(sorted(tal.items()))) + '\n'); log.write('odd structures NOT explained (exc + b2full even): %s\n' % bad); log.close()
print(dict(tal)); print('unexplained', len(bad))
