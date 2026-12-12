"""P377 step 2: is the window chain local?  For each state and several 0/1 price vectors tau on the window ports:
  W_chain(tau)  = LP of the window chain (singletons coupled), as in flow376.lp_split;
  W_split(tau)  = min over mu in {0, 1/2, 1}^(interior singletons) of sum_s w_s, where w_s is the LP of window s alone with its
                  port prices, the singleton S(s) (s = 2..k-1) carrying weight iota*(1-mu) in W(s-1) (edge Su) and iota*mu in W(s) (Sl).
  Always W_split >= W_chain (Lagrangian).  Question: equality?  Also recorded: W_split with mu restricted to {0,1} and to {1/2}.
Price vectors per state: tau = 0; the P376 0/1 optimum (solve01); every single window port alone; 10 random 0/1 vectors on window ports.
usage: python3 wsplit377.py OUT.json OUT.log INPUT.json[,...] [--every n] [--max n] [--seed n]"""
import sys, os, json, itertools, collections, random
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'p376')); sys.path.insert(0, os.path.join(HERE, '..', 'p375'))
import flow376 as F
PR = F.PR; C = F.C; R = F.R
ARGV = list(sys.argv)

def window_split(G, tau, mus):
    """sum over windows of local LPs, singleton weights split by mu (dict singleton Q -> share on the lower window Sl side)"""
    k = G['k']; wins = [(2*s - 1, 2*s + 2) for s in range(1, k)]
    total = 0.0
    for w in wins:
        s = (w[0] + 1) // 2
        keys = {}; obj = {}
        cyc = []
        for Q in G['cyc'][w]:
            key = ('w', s, Q); cyc.append(key)
            if Q in G['io']:
                wt = G['io'][Q]
                if len(G['owners'][Q]) == 2 and all(G['iswin'](x) for x in G['owners'][Q]):   # shared singleton
                    o = sorted(G['owners'][Q])
                    wt = wt * (mus[Q] if w == o[1] else (1 - mus[Q]))     # o[1] = the higher window, where Q is Sl
                obj[key] = wt
            elif G['shared'](Q) and tau.get(Q, 0):
                D, lower, _ = G['D_of'](Q); obj[key] = -D if w == lower else D
        total += R.lp_value(obj, [cyc]) if cyc else 0.0
    return total

def analyse(chi, N, rng):
    G = F.build(chi, N); k = G['k']
    wins = [f for f in G['faces'] if G['iswin'](f)]
    wports = sorted(Q for Q in G['owners'] if G['shared'](Q) and any(G['iswin'](x) for x in G['owners'][Q]))
    sing = sorted(Q for Q in G['owners'] if len(G['owners'][Q]) == 2 and all(G['iswin'](x) for x in G['owners'][Q]))
    val01, tau_opt = F.solve01(G)
    taus = [('zero', {}), ('opt', {Q: t for Q, t in tau_opt.items() if Q in wports})]
    taus += [('single', {Q: 1}) for Q in wports]
    for _ in range(10):
        taus.append(('rand', {Q: rng.randint(0, 1) for Q in wports}))
    rows = []
    for name, tau in taus:
        wc = R.lp_value(*F_chain_args(G, tau, wins)) if wins else 0.0
        best = {}
        for grid, lab in (((0, 1), '01'), ((0.5,), 'half'), ((0, 0.5, 1), 'all')):
            b = 10 ** 9
            for combo in itertools.product(grid, repeat=len(sing)):
                b = min(b, window_split(G, tau, dict(zip(sing, combo))))
            best[lab] = round(b, 6)
        rows.append(dict(name=name, nport=sum(tau.values()), chain=round(wc, 6), **best))
    return dict(k=k, LP_val01=round(val01, 6), nsing=len(sing), rows=rows)

def F_chain_args(G, tau, fs):
    keymap = {}
    def key(Q, f):
        return keymap.setdefault((Q, f) if G['shared'](Q) else Q, len(keymap))
    cycles = [[key(Q, f) for Q in G['cyc'][f]] for f in fs if G['cyc'][f]]
    obj = {}
    for f in fs:
        for Q in G['cyc'][f]:
            if Q in G['io']: obj[key(Q, f)] = G['io'][Q]
            elif G['shared'](Q) and tau.get(Q, 0):
                D, lower, _ = G['D_of'](Q); obj[key(Q, f)] = -D if f == lower else D
    return obj, cycles

if __name__ == '__main__':
    args = sys.argv[1:]; every = 1; mx = 10 ** 9; seed = 1
    for flag in ('--every', '--max', '--seed'):
        if flag in args:
            i = args.index(flag); v = int(args[i + 1]); del args[i:i + 2]
            every, mx, seed = (v if flag == '--every' else every), (v if flag == '--max' else mx), (v if flag == '--seed' else seed)
    outj, outl, spec = args
    rng = random.Random(seed)
    states = PR.load(spec, every, mx); out = []; tal = collections.Counter()
    for st in states:
        chi = C.chirotope_of(st['g']) if 'g' in st else np.array(st['chi'], dtype=np.int8)
        N = len(st['g']) if 'g' in st else st['N']
        r = analyse(chi, N, rng); r['src'] = st['src']; out.append(r); V = N + 1
        tal['V=%d states' % V] += 1
        for row in r['rows']:
            for lab in ('01', 'half', 'all'):
                tal['V=%d %s: split(%s) = chain' % (V, row['name'], lab)] += abs(row[lab] - row['chain']) < 1e-6
                tal['V=%d %s: split(%s) - chain max' % (V, row['name'], lab)] = max(tal['V=%d %s: split(%s) - chain max' % (V, row['name'], lab)], round(row[lab] - row['chain'], 3))
            tal['V=%d %s rows' % (V, row['name'])] += 1
    json.dump(out, open(outj, 'w'))
    with open(outl, 'w') as fh:
        fh.write('# command: python3 %s\n' % ' '.join(ARGV))
        for kk in sorted(tal): fh.write('%s: %s\n' % (kk, tal[kk]))
    print(open(outl).read())
