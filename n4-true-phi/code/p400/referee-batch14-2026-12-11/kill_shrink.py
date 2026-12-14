"""Shrink the k = 9 kill paths: delete any two vectors (all pairs), keep generic, compute own exact game; report deletions with game > 0.
Repeats greedily down to the smallest k reached.  usage: python3 kill_shrink.py PKG CERT.json OUT.json LOG"""
import sys, os, json, itertools
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import ownlib as O
PKG, CERT, OUTJ, LOGF = sys.argv[1:5]; F = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); F.write(s + '\n'); F.flush()
log('# command: python3 kill_shrink.py ' + ' '.join(sys.argv[1:]))
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
best = {}
for ci, cert in enumerate(json.load(open(CERT))['certs']):
    frontier = [cert['g']]; level = 0
    while frontier:
        level += 1; mx = None; ntest = 0
        nxt = []
        for g in frontier:
            N = len(g)
            if N <= 10: continue
            for i, j in itertools.combinations(range(N), 2):
                h = [p for t, p in enumerate(g) if t not in (i, j)]
                C = O.chi_from_coords([[Fr(x) for x in p] for p in h])
                if C is None: continue
                gm = O.game(O.State(C), bt, wt); ntest += 1; mx = gm if mx is None else max(mx, gm)
                if gm > 0:
                    k = (len(h) - 2) // 2
                    if k not in best or gm > best[k][0]: best[k] = (gm, h, ci, (i, j))
                    nxt.append(h)
        log('cert %d, deletion level %d: %d generic paths with two vectors deleted, max game %s' % (ci, level, ntest, mx))
        # keep a few distinct per level
        seen = set(); frontier = []
        for h in nxt:
            key = O.chi_from_coords([[Fr(x) for x in p] for p in h]).tobytes()
            if key in seen: continue
            seen.add(key); frontier.append(h)
            if len(frontier) >= 6: break
        if frontier: log('cert %d: %d distinct positive paths with N = %d' % (ci, len(seen), len(frontier[0])))
    if ci >= 2: break
for k in sorted(best): log('smallest found: k = %d game %d (cert %d, deleted %s)' % (k, best[k][0], best[k][2], best[k][3]))
json.dump({str(k): dict(game=v[0], g=v[1]) for k, v in best.items()}, open(OUTJ, 'w'), indent=1)
