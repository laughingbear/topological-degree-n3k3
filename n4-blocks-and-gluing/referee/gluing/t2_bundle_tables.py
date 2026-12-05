# t2_bundle_tables.py -- dumps the bundle's own chain tables (gluing/chaingen2.py + gluing/tp.py) for every case; run with RINF=1 for the family T'.
# Usage: RINF=1 U3=... python3 -I t2_bundle_tables.py bundle_dir out.json case_file ...
import sys, os, json
sys.path.insert(0, os.path.join(sys.argv[1], 'gluing')); import chaingen2 as G
U = tuple(int(x) for x in os.environ['U3'].split(',')); V = 25; sh = G.Shape(V, U); at = lambda S: tuple(sorted(x % V for x in S)); out = []
for fn in sys.argv[3:]:
    d = json.load(open(fn)); f = d['LEVEL']
    for c in d['cases']:
        T = G.tables(sh, [at(t) for t in c['bits']], cube=[(at(fq), s) for fq, s in c['cube']], solver='glucose4', fixmin=f, fixmax=f)
        out.append({'file': os.path.basename(fn), 'level': f, 'T': T})
json.dump({'RINF': os.environ.get('RINF'), 'NEG': G.NEG, 'cases': out}, open(sys.argv[2], 'w'))
