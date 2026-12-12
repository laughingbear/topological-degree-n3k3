"""P385 prep: all census states (as in P380/P384) with chirotope sign vectors and the exact game (count380 'opt').
usage: python3 prep385.py OUT.json COUNT380_PART_JSONS... -- SET=FILE[,..] ... [--every SET=n]"""
import sys, os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p378'))
import walk378 as W, census378 as C
args = sys.argv[1:]; out = args[0]; i = args.index('--'); parts = args[1:i]; rest = args[i + 1:]
info = {}
for p in parts:
    for r in json.load(open(p))['rows']: info[(r['set'], r['src'], r['idx'])] = (r['U0'], r['opt'])
every = {}; sets = []; j = 0
while j < len(rest):
    if rest[j] == '--every': nm, v = rest[j + 1].split('='); every[nm] = int(v); j += 2
    else: nm, fs = rest[j].split('=', 1); sets.append((nm, fs)); j += 1
rows = []; TIX = {}
for nm, fs in sets:
    for kind, N, data, src, idx in C.load(fs, every.get(nm, 1)):
        key = (nm, src, idx)
        if key not in info: continue
        tix = TIX.setdefault(N, W.tix_of(N))
        vec = np.array(data, dtype=np.int8) if kind == 'chi' else W.chi_vec_from_coords(data, tix)
        rows.append(dict(set=nm, src=src, idx=idx, N=N, U0=info[key][0], game=info[key][1], chi=[int(x) for x in vec]))
json.dump(dict(argv=sys.argv, kept=rows), open(out, 'w'))
print('census states collected:', len(rows), 'of', len(info), '; U0 > 0:', sum(r['U0'] > 0 for r in rows))
