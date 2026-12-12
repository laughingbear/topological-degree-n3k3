"""P386 (1)+(2): bookkeeping identity and source-local existence lemmas on all census states.
usage: python3 book386.py STATES.json OUT.json LOG PART/NPARTS"""
import sys, os, json, time, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p385')); sys.path.insert(0, os.path.join(HERE, '..', 'p378'))
import face385 as F
W = F.W
def analyse(fc):
    A = fc.A; k = fc.k
    nc = collections.Counter(A[b]['c'] for b in fc.blocks)
    n3iso = sum(1 for b in fc.blocks if A[b]['c'] == 3 and not any(Q is not None for Q in A[b]['ports'].values()))
    eR = [int(fc.c0[('R', r)] - len(fc.runs[r])) for r in range(len(fc.runs))]
    ident = nc[3] - nc[1] - 2 * nc[0] + sum(eR) - 1
    r = dict(k=k, U0=int(fc.U0), nc={c: nc[c] for c in range(5)}, n3iso=n3iso, eR=eR, ident_ok=(ident == fc.U0))
    structs = [s for s in fc.structures(4) if s[1] <= -2]
    covered = set(); covered_ports = set()
    for s in structs:
        covered |= s[2]
        for i in s[0]: covered_ports.add(fc.taus[i])
    # (L1) B3 blocks with >= 1 shared port
    l1 = []; fails = []
    for b in fc.blocks:
        if A[b]['c'] != 3: continue
        ps = [Q for Q in A[b]['ports'].values() if Q is not None]
        if not ps: continue
        ok = ('B', b) in covered
        l1.append(ok)
        if not ok:
            nb = []
            for name, Q in A[b]['ports'].items():
                if Q is None: continue
                other = [n for n in fc.ends[Q] if n != ('B', b)][0]
                if other[0] == 'B':
                    oa = A[other[1]]; nb.append((name, 'B%d' % oa['c'], ''.join(sorted(n for n, q in oa['ports'].items() if q is not None))))
                else:
                    d = fc.ncost(other, frozenset([Q])) - fc.c0[other]; nb.append((name, 'R', int(d)))
            fails.append(dict(block=list(b), ports=sorted(A[b]['ports']), shared=sorted(n for n, q in A[b]['ports'].items() if q is not None), nb=nb))
    # (L1') run ports with single change -1 ; (L1'') runs with e_R > 0
    l1p = []; l1pp = []; failp = []
    for rr in range(len(fc.runs)):
        n = ('R', rr)
        for Q in fc.nports[n]:
            d = fc.ncost(n, frozenset([Q])) - fc.c0[n]
            if d == -1:
                ok = Q in covered_ports; l1p.append(ok)
                if not ok:
                    other = [m for m in fc.ends[Q] if m != n][0]
                    oa = A[other[1]] if other[0] == 'B' else None
                    failp.append(('B%d' % oa['c'], ''.join(sorted(nm for nm, q in oa['ports'].items() if q is not None))) if oa else ('R',))
        if eR[rr] > 0: l1pp.append(n in covered)
    r.update(L1=(sum(l1), len(l1)), L1p=(sum(l1p), len(l1p)), L1pp=(sum(l1pp), len(l1pp)), L1fails=fails, L1pfails=failp,
             nstruct=len(structs), maxsave=max([-s[1] for s in structs], default=0))
    return r
if __name__ == '__main__':
    st, outj, logf, part = sys.argv[1:5]; a, b = map(int, part.split('/'))
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); log.flush()
    rows = json.load(open(st))['kept']; res = []; tal = collections.Counter(); t0 = time.time(); TIX = {}
    ftypes = collections.Counter(); fptypes = collections.Counter()
    for j, row in enumerate(rows):
        if j % b != a: continue
        N = row['N']; tix = TIX.setdefault(N, W.tix_of(N))
        fc = F.Face(np.array(row['chi'], dtype=np.int8), N, tix)
        r = analyse(fc); r.update(set=row['set'], src=row['src'], idx=row['idx'], N=N, game=row['game']); res.append(r)
        tal['states'] += 1; tal['ident_ok'] += r['ident_ok']; tal['U0>0'] += r['U0'] > 0
        for key in ('L1', 'L1p', 'L1pp'):
            tal[key + ' ok'] += r[key][0]; tal[key + ' total'] += r[key][1]; tal[key + ' states with a failure'] += r[key][0] < r[key][1]
            if r['U0'] > 0: tal[key + ' states with a failure, U0>0'] += r[key][0] < r[key][1]
        tal['n3iso total'] += r['n3iso']; tal['states with n3iso>0'] += r['n3iso'] > 0; tal['states with n3iso>0 and U0>0'] += (r['n3iso'] > 0 and r['U0'] > 0)
        tal['maxsave>=4'] += r['maxsave'] >= 4
        for f in r['L1fails']: ftypes[str(sorted(f['nb']))] += 1
        for f in r['L1pfails']: fptypes[str(f)] += 1
        if len(res) % 1000 == 0: log.write('%d states %.0fs\n' % (len(res), time.time() - t0)); log.flush()
    log.write(json.dumps(dict(sorted(tal.items()))) + '\n')
    log.write('L1 failing B3 neighbourhoods (port, neighbour type, neighbour shared ports | run single change): %s\n' % json.dumps(ftypes.most_common(40)))
    log.write('L1p failing partner faces: %s\n' % json.dumps(fptypes.most_common(20)))
    log.write('elapsed %.0f s\n' % (time.time() - t0)); log.close()
    json.dump(dict(argv=sys.argv, rows=res), open(outj, 'w')); print(dict(tal), '%.0fs' % (time.time() - t0))
