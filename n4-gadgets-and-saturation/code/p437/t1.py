
"""t1.py -- P437 T1: any-vertex deletion.  usage: python3 t1.py <set> <out.jsonl> [nproc] [delta 0/1]
sets: S1 S2 S3 S4_10 S4_12.  Library: rlib22 (batch-22 referee, reviewed), exact LP (primal = dual in Fractions)."""
import sys, json, time, itertools, os
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rlib22 as R
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')

def budget(n): return (n - 1) // 2            # ceil((n-2)/2) = B(n) - B(n-1)
assert all(R.Bn(n) - R.Bn(n - 1) == budget(n) for n in range(3, 30))

def norm_mask(N, ch):
    if ch[(0, 1, 2)] < 0: ch = {t: -s for t, s in ch.items()}
    return R.chi_to_mask(N, ch)

def instances(name):
    out = []
    if name == 'S1':
        d = json.load(open(D + '/p433_saturated.json'))
        for N in (6, 8, 10, 12):
            for h in d[str(N)]: out.append(('sat N=%d' % N, N, int(h, 16)))
    elif name == 'S2':
        tags = {7: 'DEG', 8: 'DEG', 11: 'FB', 12: 'FB', 13: 'FB'}
        for line in open(D + '/p435_vectors.jsonl'):
            r = json.loads(line); G = r['int_vectors']; N = len(G)
            out.append(('%s N=%d' % (tags[N], N), N, int(r['mask'], 16)))
    elif name == 'S3':
        d = json.loads(open(D + '/freecmax22_N9.log').read().strip().splitlines()[0])
        assert d['N'] == 9 and len(d['free_list']) == 69
        for e in d['free_list']: out.append(('Cmax N=9', 9, int(e['m'], 16)))
    elif name in ('S4_10', 'S4_12'):
        N = int(name[3:]); d = json.load(open(D + '/p433_saturated.json')); seen = set()
        for h in d[str(N)]:
            ch = R.mask_to_chi(N, int(h, 16))
            for m in range(N):
                cm = R.restrict_chi(ch, [x for x in range(N) if x != m]); k = norm_mask(N - 1, cm)
                if k not in seen: seen.add(k); out.append(('minor of sat N=%d' % N, N - 1, k))
    return out

def exact_lp(C, obj=None):
    r = R.lp(C, obj=obj)
    return (r['val'] if r['exact'] else None), r

def one(arg):
    tag, N, mask, want_delta = arg
    t0 = time.time(); n = N - 1
    ch = R.mask_to_chi(N, mask); C = R.Chiro(N, ch)
    phi, _ = exact_lp(C)
    rec = {'tag': tag, 'N': N, 'mask': hex(mask), 'U': C.U, 'B': R.Bn(n), 'budget': budget(n),
           'Phi': str(phi), 'arcdeg': C.arcdeg(), 'rows': []}
    base = dict(C.iota)
    for m in range(N):
        L = [x for x in range(N) if x != m]
        cm = R.restrict_chi(ch, L); Cm = R.Chiro(N - 1, cm)
        pm, _ = exact_lp(Cm)
        row = {'m': m, 'U_minor': Cm.U, 'Phi_minor': str(pm),
               'drop': (str(phi - pm) if (phi is not None and pm is not None) else None)}
        if want_delta:
            diff = dict(base)
            for Sp, io in Cm.iota.items():
                S = tuple(L[x] for x in Sp)
                assert S in C.sig and -C.sig[S] == io
                diff[S] = diff.get(S, 0) - io
            dv, _ = exact_lp(C, obj=diff)
            row['delta'] = str(dv) if dv is not None else None
            row['lost'] = sum(1 for S in base if m in S); row['new'] = sum(1 for Sp in Cm.iota if tuple(L[x] for x in Sp) not in base)
        rec['rows'].append(row)
    rec['sec'] = round(time.time() - t0, 1)
    return rec

if __name__ == '__main__':
    name, outp = sys.argv[1], sys.argv[2]
    nproc = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    wd = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    inst = instances(name); print('set', name, 'instances', len(inst), flush=True)
    with open(outp, 'w') as f, Pool(nproc) as P:
        for rec in P.imap(one, [(a, b, c, wd) for a, b, c in inst]):
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(rec['tag'], rec['mask'][:14], 'U', rec['U'], 'Phi', rec['Phi'], 'B', rec['B'], 'sec', rec['sec'], flush=True)
    print('done', flush=True)
