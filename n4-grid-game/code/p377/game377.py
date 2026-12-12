"""P377 step 3: the GRID GAME.  Abstract data of a state: for every block (s,t) its crossing count c and which of its four shared edges
(Xlo t0t1, Xup t1t2, Ylo t3t4, Yup t4t5) are facets (a boundary one, with no partner face, is a facet with price fixed to 0); for every window W(s) which of a3,a4,b3,b4 and Sl,Su cross and which of its two
ports (Xup t1t2, Ylo t3t4) are facets.  Labels: tau_Q in {0,1} on every shared X/Y facet, mu_S in {0,1} on every interior singleton
S(s), s = 2..k-1 (mu = 1: S(s) assigned to W(s) as Sl; 0: to W(s-1) as Su; end singletons fixed to their only window).
Face excess from the two finite tables (table375.log for blocks: value - 2; table377w.log for windows: value - 2 - sigma_l - sigma_u).
Game value = min over labels of the total excess, by MILP.  Claim to test: game value = (P376 0/1 optimum) - k^2 on every state,
and game value <= 0 (the grid labelling lemma) everywhere.  The game uses no coordinates, no chirotope beyond the local types.
usage: python3 game377.py OUT.json OUT.log INPUT.json[,...] [--every n] [--max n] [--nocheck]"""
import sys, os, json, re, itertools, collections
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'p376')); sys.path.insert(0, os.path.join(HERE, '..', 'p375'))
import flow376 as F
PR = F.PR; C = F.C; R = F.R
ARGV = list(sys.argv)
BLOCK_EDGE = {(0, 1): 'Xlo', (1, 2): 'Xup', (3, 4): 'Ylo', (4, 5): 'Yup'}
WIN_EDGE = {(1, 2): 'Xup', (3, 4): 'Ylo'}
WIN_H = {(4, 5): 'Sl', (2, 5): 'a3', (2, 3): 'a4', (0, 5): 'b3', (0, 3): 'b4', (0, 1): 'Su'}

def load_tables():
    bt = {}
    for l in open(os.path.join(HERE, '..', 'p375', 'out', 'table375.log')):
        m = re.match(r"c=(\d) shared=\[(.*?)\] tau=\[(.*?)\] :: \{'(\S+)': \d+\}$", l.strip())
        if not m: continue
        c, sh, tau, v = m.groups(); sh = tuple(sh.split(',')) if sh else ()
        pr = frozenset(x.split('=')[0] for x in tau.split(',') if x.endswith('=1')) if tau != '-' else frozenset()
        bt[(int(c), frozenset(sh), pr)] = float(v)
    wt = {}
    for l in open(os.path.join(HERE, 'out', 'table377w.log')):
        m = re.match(r"tile=(\S+) sing=(\S+) ports=\[(.*?)\] tau=\[(.*?)\] sigma=\((\d),(\d)\) :: \{'(\S+)': \d+\}$", l.strip())
        if not m: continue
        tile, sing, ports, tau, sl, su, v = m.groups()
        tile = frozenset(re.findall(r'[ab][34]', tile)); sing = frozenset(re.findall(r'S[lu]', sing))
        ports = frozenset(ports.split(',')) if ports else frozenset()
        pr = frozenset(x.split('=')[0] for x in tau.split(',') if x.endswith('=1')) if tau != '-' else frozenset()
        wt[(tile, sing, ports, pr, int(sl), int(su))] = float(v)
    return bt, wt

def abstract(G):
    """abstract grid data from a built state"""
    k = G['k']; faces = []
    for f in G['faces']:
        T = sorted(R.T_of(*f)); pos = {x: i for i, x in enumerate(T)}
        edges = {}
        for Q in G['cyc'][f]:
            e = tuple(sorted(pos[x] for x in T if not (Q >> x) & 1)) if isinstance(Q, int) else None
            edges[e] = Q
        if G['iswin'](f):
            s = (f[0] + 1) // 2
            Hs = frozenset(WIN_H[e] for e in edges if e in WIN_H and edges[e] in G['io'])
            ports = {WIN_EDGE[e]: (edges[e] if G['shared'](edges[e]) else None) for e in edges if e in WIN_EDGE}
            sl = edges.get((4, 5)); su = edges.get((0, 1))
            faces.append(dict(kind='W', s=s, tile=frozenset(x for x in Hs if x[0] in 'ab'), sing=frozenset(x for x in Hs if x[0] == 'S'),
                              ports=ports, Sl=(sl if sl in G['io'] else None), Su=(su if su in G['io'] else None)))
        else:
            c = sum(1 for e in edges if e in ((2, 5), (2, 3), (0, 5), (0, 3)) and edges[e] in G['io'])
            ports = {BLOCK_EDGE[e]: (edges[e] if G['shared'](edges[e]) else None) for e in edges if e in BLOCK_EDGE}
            faces.append(dict(kind='B', st=((f[0] + 1) // 2, f[1] // 2), c=c, ports=ports))
    return faces

def solve_game(faces, k, bt, wt):
    # label variables
    Qs = sorted({Q for fc in faces for Q in fc['ports'].values() if Q is not None})
    qix = {Q: i for i, Q in enumerate(Qs)}
    sings = list(range(2, k))                      # interior singletons S(s), s=2..k-1
    six = {s: len(Qs) + i for i, s in enumerate(sings)}
    nlab = len(Qs) + len(sings)
    cols = []; cost = []; rows_eq = []; rows_link = []   # z variables per (face, combo)
    for fi, fc in enumerate(faces):
        combos = []
        if fc['kind'] == 'B':
            names = sorted(fc['ports'])
            for bits in itertools.product((0, 1), repeat=len(names)):
                if any(b and fc['ports'][n] is None for n, b in zip(names, bits)): continue
                pr = frozenset(n for n, b in zip(names, bits) if b)
                v = bt[(fc['c'], frozenset(names), pr)]
                combos.append((v, {qix[fc['ports'][n]]: b for n, b in zip(names, bits) if fc['ports'][n] is not None}))
        else:
            s = fc['s']; names = sorted(fc['ports'])
            for bits in itertools.product((0, 1), repeat=len(names)):
                if any(b and fc['ports'][n] is None for n, b in zip(names, bits)): continue
                pr = frozenset(n for n, b in zip(names, bits) if b)
                for sl in (0, 1):
                    for su in (0, 1):
                        if s == 1 and sl == 0: continue            # S(1) belongs to W(1)
                        if s == k - 1 and su == 0: continue        # S(k) belongs to W(k-1)
                        v = wt[(fc['tile'], fc['sing'], frozenset(names), pr, sl, su)]
                        lab = {qix[fc['ports'][n]]: b for n, b in zip(names, bits) if fc['ports'][n] is not None}
                        if s >= 2: lab[six[s]] = sl                # mu_{S(s)} = 1 iff assigned to W(s) (as Sl)
                        if s + 1 <= k - 1: lab[six[s + 1]] = 1 - su   # S(s+1) assigned to W(s) as Su iff mu_{S(s+1)} = 0
                        combos.append((v, lab))
        start = len(cols)
        for v, lab in combos:
            cols.append((fi, lab)); cost.append(v)
        rows_eq.append(list(range(start, len(cols))))
        labs = set(l for _, lab in combos for l in lab)
        for l in labs:
            rows_link.append((l, [start + j for j, (_, lab) in enumerate(combos) if lab.get(l, 0) == 1]))
    nz = len(cols); nvar = nz + nlab
    rr, cc, vv, lo, hi = [], [], [], [], []
    r = 0
    for zs in rows_eq:
        for j in zs: rr.append(r); cc.append(j); vv.append(1.0)
        lo.append(1); hi.append(1); r += 1
    for l, zs in rows_link:
        for j in zs: rr.append(r); cc.append(j); vv.append(1.0)
        rr.append(r); cc.append(nz + l); vv.append(-1.0); lo.append(0); hi.append(0); r += 1
    A = coo_matrix((vv, (rr, cc)), shape=(r, nvar)).tocsr()
    c = np.concatenate([np.array(cost), np.zeros(nlab)])
    res = milp(c, constraints=LinearConstraint(A, lo, hi), integrality=np.ones(nvar), bounds=Bounds(0, 1), options=dict(time_limit=120))
    assert res.status == 0, res.message
    return float(res.fun), res

if __name__ == '__main__':
    args = sys.argv[1:]; every = 1; mx = 10 ** 9; check = True
    if '--nocheck' in args: args.remove('--nocheck'); check = False
    for flag in ('--every', '--max'):
        if flag in args:
            i = args.index(flag); v = int(args[i + 1]); del args[i:i + 2]
            if flag == '--every': every = v
            else: mx = v
    outj, outl, spec = args
    bt, wt = load_tables()
    states = PR.load(spec, every, mx); out = []; tal = collections.Counter()
    for st in states:
        chi = C.chirotope_of(st['g']) if 'g' in st else np.array(st['chi'], dtype=np.int8)
        N = len(st['g']) if 'g' in st else st['N']
        G = F.build(chi, N); k = G['k']; faces = abstract(G)
        gv, _ = solve_game(faces, k, bt, wt)
        row = dict(k=k, game=round(gv, 6), src=st['src'],
                   nB=dict(collections.Counter(fc['c'] for fc in faces if fc['kind'] == 'B')),
                   iso3=sum(1 for fc in faces if fc['kind'] == 'B' and fc['c'] == 3 and not any(v is not None for v in fc['ports'].values())))
        if check:
            val01, _ = F.solve01(G); row['val01'] = round(val01, 6)
        out.append(row); V = N + 1
        tal['V=%d states' % V] += 1
        tal['V=%d game <= 0' % V] += gv <= 1e-6
        tal['V=%d game max' % V] = max(tal.get('V=%d game max' % V, -999), round(gv, 3))  # batch-10 E3 fix: running max no longer starts at 0
        if check: tal['V=%d game = val01 - k^2' % V] += abs(gv - (val01 - k * k)) < 1e-6
    json.dump(out, open(outj, 'w'))
    with open(outl, 'w') as fh:
        fh.write('# command: python3 %s\n' % ' '.join(ARGV))
        for kk in sorted(tal): fh.write('%s: %s\n' % (kk, tal[kk]))
    print(open(outl).read())
