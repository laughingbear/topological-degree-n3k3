"""Item 4/6c (OWN): does 'pricing only one direction' fail with the singletons left FREE?  G_Xonly = game with every Y facet unpriced
(mu free); G_Yonly = game with every X facet unpriced (mu free).  P396's G_row additionally fixes every mu = 1.
usage: python3 item6c_onedir.py PKG LOG"""
import sys, os, json, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import ownlib as O
PKG, LOGF = sys.argv[1], sys.argv[2]; F = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); F.write(s + '\n')
log('# command: python3 item6c_onedir.py ' + ' '.join(sys.argv[1:]))
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
cen = json.load(open(os.path.join(PKG, 'data/census385_states.json')))['kept']
real = set(json.load(open(os.path.join(PKG, 'data/census_real_idx.json')))['idx'])
rowof = lambda f: f[1] if f[0] == 'W' else f[1][0]
T = collections.Counter(); ex = []
for i, r in enumerate(cen):
    C = O.chi_from_vec(json.loads(r['chi']) if isinstance(r['chi'], str) else r['chi'], int(r['N'])); S = O.State(C)
    Xv = [v for v in S.vars if v[0] == 'P' and len({rowof(f) for f in S.owners[v[1]]}) == 2]
    Yv = [v for v in S.vars if v[0] == 'P' and len({rowof(f) for f in S.owners[v[1]]}) == 1]
    gY = O.game(S, bt, wt, {v: 0 for v in Xv}); gX = O.game(S, bt, wt, {v: 0 for v in Yv})
    grp = 'real' if i in real else 'abstract'
    T[(grp, 'states')] += 1; T[(grp, 'Y-only game > 0')] += gY > 0; T[(grp, 'X-only game > 0')] += gX > 0
    T[(grp, 'both > 0')] += min(gX, gY) > 0
    if i == 3454 or (min(gX, gY) > 0 and len(ex) < 5): ex.append((i, grp, S.k, int(r['game']), gY, gX))
for k in sorted(T): log(k, T[k])
for e in ex: log('census#%d (%s, k=%d): game %d, Y-only (X unpriced, mu free) %d, X-only (Y unpriced, mu free) %d' % e)
