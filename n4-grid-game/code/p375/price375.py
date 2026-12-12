"""P375: fixed-price (Lagrangian / discharging) upper bounds for the parity LP.
For every crossing shared X/Y facet Q of two parity faces: split it into one copy per face; objective +lam on the copy in face f, with
lam = -tau * D_Q on Q's lower face and +tau * D_Q on its upper face (D_Q = chi of the shared triangle: Delta_b for X, Delta_a for Y).
Prices cancel, so UB(tau) = LP(split faces with prices; singletons coupled) >= parity LP.  tau = 0 gives Z0 (Lemma S's bound).
Also a catalogue per state: c_f of blocks, isolated B3 (no shared X/Y facet on the cycle), E, D (window-row deficit), n_B1, n_B0.
Everything is computed from the chirotope (chiro373), so coordinate states and abstract chirotopes are treated alike.
usage: python3 price375.py OUT.json OUT.log INPUT.json[,INPUT2...] [--every n] [--max n] [--taus 0,0.5,1]
       INPUT: lists/dicts of states with 'g' (coordinates) or 'chi' + 'N' (P373 kept chirotopes inside walk files)"""
import sys, os, json, itertools, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'p373'))
import chiro373 as C
R = C.R
ARGV = list(sys.argv)

def tile_pairs(s, t):
    return [(2*s-1, 2*t), (2*s-1, 2*t+1), (2*s, 2*t), (2*s, 2*t+1)]

def load(spec, every, mx):
    out = []
    for fn in spec.split(','):
        D = json.load(open(fn))
        if isinstance(D, dict):
            if 'kept' in D and 'N' in D:
                out += [dict(chi=r['chi'], N=D['N'], src=os.path.basename(fn)) for r in D['kept']]
                continue
            D = D.get('states') or D.get('tight') or D.get('kept') or []
        out += [dict(g=r['g'], src=os.path.basename(fn)) for r in D if 'g' in r]
    return out[::every][:mx]

def analyse(chi, N, taus):
    k = (N - 2) // 2; K2 = k * k
    lab = C.use_chirotope(chi, N)
    cp = R.crossing_pairs(lab)
    io = {R.S(*p): R.iota(lab, *p) for p in cp}
    faces = R.parity_faces(k)
    cyc = {f: [R.Qmask_of_edge(R.T_of(*f), e) for e in R.cycle_from_path(lab, R.T_of(*f))] for f in faces}
    owners = collections.defaultdict(list)
    for f, c in cyc.items():
        for Q in c:
            owners[Q].append(f)
    iswin = lambda f: f[1] - f[0] == 3
    def shared_xy(Q):
        o = owners[Q]
        return len(o) == 2 and not all(iswin(x) for x in o)
    def D_of(Q):
        f1, f2 = owners[Q]
        if f1[1] == f2[1]:                      # X: same b
            b = f1[1]; lower = min(f1, f2)
            return R.sgn(R.det3(lab[b - 1], lab[b], lab[b + 1])), lower
        a = f1[0]; lower = min(f1, f2, key=lambda f: f[1])   # Y: same a
        return R.sgn(R.det3(lab[a - 1], lab[a], lab[a + 1])), lower
    res = dict(N=N, k=k, U=len(cp))
    # catalogue
    cnt = {(s, t): sum(p in cp for p in tile_pairs(s, t)) for s in range(1, k + 1) for t in range(s + 2, k + 1)}
    B = lambda s, t: (2*s - 1, 2*t)
    nb = collections.Counter(cnt.values())
    iso3 = sum(1 for (s, t), c in cnt.items() if c == 3 and not any(shared_xy(Q) for Q in cyc[B(s, t)]))
    res.update(nB=dict(nb), iso3=iso3, E=nb[3] - nb[1] - 2 * nb[0])
    # LPs
    def lp(tau, fs=None):
        fs = fs or faces
        keymap = {}
        def key(Q, f):
            if shared_xy(Q) and tau is not None:
                return keymap.setdefault((Q, f), len(keymap))
            return keymap.setdefault(Q, len(keymap))
        cycles = [[key(Q, f) for Q in cyc[f]] for f in fs if cyc[f]]
        obj = {}
        for f in fs:
            for Q in cyc[f]:
                if Q in io:
                    obj[key(Q, f)] = io[Q]
                elif shared_xy(Q) and tau:
                    D, lower = D_of(Q)
                    obj[key(Q, f)] = obj.get(key(Q, f), 0) + (-tau * D if f == lower else tau * D)
        return R.lp_value(obj, cycles)
    res['LP'] = round(lp(None), 6)                 # the parity LP (no splitting)
    wins = [(2*s - 1, 2*s + 2) for s in range(1, k)]
    Wd = lp(0.0, wins)
    res['Wd'] = round(Wd, 6); res['D'] = round((3 * k - 2) - Wd, 6)
    res['UB'] = {str(t): round(lp(t), 6) for t in taus}
    return res

def main():
    args = sys.argv[1:]; every = 1; mx = 10 ** 9; taus = [0.0, 0.5, 1.0]
    if '--every' in args:
        i = args.index('--every'); every = int(args[i + 1]); del args[i:i + 2]
    if '--max' in args:
        i = args.index('--max'); mx = int(args[i + 1]); del args[i:i + 2]
    if '--taus' in args:
        i = args.index('--taus'); taus = [float(x) for x in args[i + 1].split(',')]; del args[i:i + 2]
    outj, outl, spec = args
    states = load(spec, every, mx)
    rows = []; tal = collections.Counter()
    for st in states:
        if 'g' in st:
            chi = C.chirotope_of(st['g']); N = len(st['g'])
        else:
            chi = np.array(st['chi'], dtype=np.int8); N = st['N']
        r = analyse(chi, N, taus); r['src'] = st['src']; rows.append(r)
        K2 = r['k'] ** 2; V = N + 1
        tal['V=%d states' % V] += 1
        tal['V=%d E<=D' % V] += r['E'] <= r['D'] + 1e-9
        tal['V=%d iso3-B1-2B0<=D' % V] += (r['iso3'] - r['nB'].get(1, 0) - 2 * r['nB'].get(0, 0)) <= r['D'] + 1e-9
        tal['V=%d LP=k2' % V] += abs(r['LP'] - K2) < 1e-6
        for t, v in r['UB'].items():
            tal['V=%d UB(tau=%s)<=k2' % (V, t)] += v <= K2 + 1e-6
            tal['V=%d UB(tau=%s)=LP' % (V, t)] += abs(v - r['LP']) < 1e-6
            tal['V=%d UB(tau=%s)-k2 max' % (V, t)] = max(tal.get('V=%d UB(tau=%s)-k2 max' % (V, t), -99), round(v - K2, 3))
    json.dump(rows, open(outj, 'w'))
    with open(outl, 'w') as fh:
        fh.write('# command: python3 %s\n' % ' '.join(ARGV))
        for kk in sorted(tal):
            fh.write('%s: %s\n' % (kk, tal[kk]))
    print(open(outl).read())

if __name__ == '__main__':
    main()
