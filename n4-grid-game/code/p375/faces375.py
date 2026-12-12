"""P375: per-face breakdown of the fixed-price bound UB(tau).  For each block, its local LP with the prices on its shared X/Y facets
(lambda = -tau*D on Q's lower face, +tau*D on its upper face); the window chain (windows coupled by singletons) with prices on the
window X/Y facets.  UB(tau) = sum of block locals + window chain.  Tabulates block local values against c_f and the kinds/roles of
the shared facets on the block's cycle, and the window-chain value against 3k - 2.
usage: python3 faces375.py OUT.log INPUT.json[,...] TAU [--every n] [--max n] [--fail]   (--fail: only states with UB(tau) > k^2)"""
import sys, os, json, itertools, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import price375 as PR
C = PR.C; R = PR.R
ARGV = list(sys.argv)

def breakdown(chi, N, tau):
    k = (N - 2) // 2
    lab = C.use_chirotope(chi, N)
    cp = R.crossing_pairs(lab); io = {R.S(*p): R.iota(lab, *p) for p in cp}
    faces = R.parity_faces(k)
    cyc = {f: [R.Qmask_of_edge(R.T_of(*f), e) for e in R.cycle_from_path(lab, R.T_of(*f))] for f in faces}
    owners = collections.defaultdict(list)
    for f, c in cyc.items():
        for Q in c: owners[Q].append(f)
    iswin = lambda f: f[1] - f[0] == 3
    shared = lambda Q: len(owners[Q]) == 2 and not all(iswin(x) for x in owners[Q])
    def D_of(Q):
        f1, f2 = owners[Q]
        if f1[1] == f2[1]:
            b = f1[1]; return R.sgn(R.det3(lab[b - 1], lab[b], lab[b + 1])), min(f1, f2), 'X'
        a = f1[0]; return R.sgn(R.det3(lab[a - 1], lab[a], lab[a + 1])), min(f1, f2, key=lambda f: f[1]), 'Y'
    def local(fs):
        keymap = {}
        def key(Q, f):
            return keymap.setdefault((Q, f) if shared(Q) else Q, len(keymap))
        cycles = [[key(Q, f) for Q in cyc[f]] for f in fs if cyc[f]]
        obj = {}
        for f in fs:
            for Q in cyc[f]:
                if Q in io: obj[key(Q, f)] = io[Q]
                elif shared(Q):
                    D, lower, _ = D_of(Q); obj[key(Q, f)] = -tau * D if f == lower else tau * D
        return R.lp_value(obj, cycles) if cycles else 0.0
    out = []
    for f in faces:
        if iswin(f): continue
        s, t = (f[0] + 1) // 2, f[1] // 2
        c = sum(R.S(*p) in io for p in PR.tile_pairs(s, t))
        roles = []
        for Q in cyc[f]:
            if shared(Q):
                D, lower, kind = D_of(Q); other = [x for x in owners[Q] if x != f][0]
                roles.append('%s%s%s' % (kind, 'lo' if f == lower else 'up', 'W' if iswin(other) else 'B'))
        out.append(dict(f=f, c=c, roles=sorted(roles), val=round(local([f]), 6)))
    wins = [f for f in faces if iswin(f)]
    return k, out, round(local(wins), 6)

if __name__ == '__main__':
    args = sys.argv[1:]; every = 1; mx = 10 ** 9; onlyfail = '--fail' in args
    args = [a for a in args if a != '--fail']
    if '--every' in args:
        i = args.index('--every'); every = int(args[i + 1]); del args[i:i + 2]
    if '--max' in args:
        i = args.index('--max'); mx = int(args[i + 1]); del args[i:i + 2]
    outl, spec, tau = args[0], args[1], float(args[2])
    states = PR.load(spec, every, 10 ** 9)
    tal = collections.Counter(); tot = collections.Counter(); n = 0; wtab = collections.Counter()
    for st in states:
        if n >= mx: break
        chi = C.chirotope_of(st['g']) if 'g' in st else np.array(st['chi'], dtype=np.int8)
        N = len(st['g']) if 'g' in st else st['N']
        k, blocks, wv = breakdown(chi, N, tau)
        ub = sum(b['val'] for b in blocks) + wv
        if onlyfail and ub <= k * k + 1e-6: continue
        n += 1
        excess = 0
        for b in blocks:
            ex = round(b['val'] - 2, 3); excess += ex
            tal['V=%d c=%d roles=%s local-2=%s' % (N + 1, b['c'], ','.join(b['roles']) or '-', ex)] += 1
        wex = round(wv - (3 * k - 2), 3)
        wtab['V=%d window chain - (3k-2) = %s ; block excess sum = %s ; UB - k^2 = %s' % (N + 1, wex, round(excess, 3), round(ub - k * k, 3))] += 1
    with open(outl, 'w') as fh:
        fh.write('# command: python3 %s\n# states: %d\n' % (' '.join(ARGV), n))
        for kk, v in sorted(wtab.items()):
            fh.write('%s: %d\n' % (kk, v))
        fh.write('# block local values by (c, roles):\n')
        for kk, v in sorted(tal.items()):
            fh.write('%s: %d\n' % (kk, v))
    print(open(outl).read()[:7000])
