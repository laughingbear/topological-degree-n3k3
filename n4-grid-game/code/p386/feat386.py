"""P386 (3): per-state face-type counts for the linear-identity hunt.  usage: python3 feat386.py STATES.json OUT.json LOG"""
import sys, os, json, time, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p385')); sys.path.insert(0, os.path.join(HERE, '..', 'p378'))
import face385 as F
W = F.W
def feats(fc):
    A = fc.A; k = fc.k; c = collections.Counter()
    c['one'] = 1; c['k'] = k
    for b in fc.blocks:
        a = A[b]; sh = ''.join(sorted(n for n, q in a['ports'].items() if q is not None)); av = ''.join(sorted(a['ports']))
        c['B%d|%s|%s' % (a['c'], av, sh)] += 1
    for s, f in fc.wf.items():
        a = A[f]; sh = ''.join(sorted(n for n, q in a['ports'].items() if q is not None)); av = ''.join(sorted(a['ports']))
        c['W|%s|%s|%s|%s' % (','.join(sorted(a['tile'])), ','.join(sorted(a['sing'])), av, sh)] += 1
    c['U0'] = int(fc.U0); c['sumeR'] = int(sum(fc.c0[('R', r)] - len(fc.runs[r]) for r in range(len(fc.runs))))
    c['nruns'] = len(fc.runs); c['ntaus'] = len(fc.taus)
    return c
if __name__ == '__main__':
    st, outj, logf = sys.argv[1:4]
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
    rows = json.load(open(st))['kept']; res = []; TIX = {}; t0 = time.time()
    for row in rows:
        N = row['N']; tix = TIX.setdefault(N, W.tix_of(N))
        fc = F.Face(np.array(row['chi'], dtype=np.int8), N, tix)
        res.append(dict(feats(fc)))
    json.dump(dict(argv=sys.argv, rows=res), open(outj, 'w'))
    keys = collections.Counter(); [keys.update(r.keys()) for r in res]
    log.write('states %d, distinct feature keys %d, elapsed %.0f s\n' % (len(res), len(keys), time.time() - t0)); log.close(); print(len(res), len(keys))
