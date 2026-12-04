
# r4_tables.py -- referee: recompute full tables (L, W, R) of chosen cases with ref2 (Glucose 4, own counter) at (V,z)=(23,10), second
# step of the arc, and compare entry by entry with the certificate logs/prove4_<class>.json.  usage: r4_tables.py pkgdir sample.json out.jsonl part nparts
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import ref2
pk, sample, out, part, nparts = sys.argv[1], json.load(open(sys.argv[2])), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
jobs = sorted(((len(None or []), cl, i) for cl in sample for i in sample[cl]), key=lambda t: (t[1], t[2]))
certs = {cl: json.load(open('%s/logs/prove4_%s.json' % (pk, cl)))['cases'] for cl in sample}
jobs = sorted(((len(certs[cl][i]['bits']), cl, i) for cl in sample for i in sample[cl]))
jobs = [j for n, j in enumerate(jobs) if n % nparts == part]
V, z = 23, 10
for nb, cl, i in jobs:
    c = certs[cl][i]; t0 = time.time(); bits = [tuple(b) for b in c['bits']]; cube = [(tuple(f), s) for f, s in c['cube']]
    T = ref2.tables(V, z, c['arc'], bits, cube, step=1); C = c['tables']; mism = []
    for key in ('L', 'R'):
        mism += [[key, q, T[key][q], C[key][q]] for q in range(1 << nb) if T[key][q] != C[key][q]]
    for q in range(1 << nb):
        if T['W'][q] != C['W'][q]: mism += [['W', q, r, T['W'][q][r], C['W'][q][r]] for r in range(1 << nb) if T['W'][q][r] != C['W'][q][r]]
    ninf = sum(x == ref2.NEG for row in T['W'] for x in row)
    r = dict(cls=cl, case=i, arc=c['arc'], k=c['k'], k0=c['k0'], bits=nb, cube=len(cube), entries=(1 << nb) ** 2 + 2 * (1 << nb), neg_entries=ninf,
             mismatches=len(mism), first=mism[:10], sec=round(time.time() - t0, 1))
    open(out, 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), flush=True)
print('PART DONE', part, len(jobs), flush=True)
