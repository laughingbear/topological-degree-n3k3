"""P384 check: route cost on the collected census states (U0 > 0).  usage: python3 check384.py STARTS.json OUT.json LOG PART/NPARTS"""
import sys, os, json, time, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import route384 as R
W = R.W
st, outj, logf, part = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
a, b = map(int, part.split('/'))
log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
rows = json.load(open(st))['kept']; res = []; tal = collections.Counter(); t0 = time.time(); TIX = {}
for j, r in enumerate(rows):
    if j % b != a: continue
    N = r['N']; tix = TIX.setdefault(N, W.tix_of(N))
    e, g = R.route_eval(np.array(r['chi'], dtype=np.int8), N, tix)
    tal['states'] += 1; tal['route <= 0'] += e['route'] <= 0; tal['capped'] += e['capped']
    res.append(dict(set=r['set'], src=r['src'], idx=r['idx'], **{k: e[k] for k in ('k', 'U0', 'route', 'ncand', 'nfam', 'capped')}))
log.write(json.dumps(dict(tal)) + '\n'); log.write('elapsed %.0f s\n' % (time.time() - t0))
json.dump(dict(argv=sys.argv, rows=res), open(outj, 'w')); print(dict(tal), '%.0fs' % (time.time() - t0))
