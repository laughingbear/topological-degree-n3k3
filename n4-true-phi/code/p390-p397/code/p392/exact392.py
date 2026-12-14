"""P392 post-hoc check: exact game (reviewed DP I.game_dp) on stored 'best' states whose recorded game is a 'ub' value of 0.
Signs are computed exactly (rational determinants) from the stored coordinates.
usage: python3 exact392.py IN.json OUT.json CAPSECS"""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import walk392 as P
W, F, I = P.W, P.F, P.I
inp, outj, cap = sys.argv[1], sys.argv[2], float(sys.argv[3])
d = json.load(open(inp)); N = d['N']; tix = W.tix_of(N); t_end = time.time() + cap
todo = [b for b in d['best'] if b['mode'] == 'ub' and b['game'] == 0]
res = []
for i, b in enumerate(todo):
    if time.time() > t_end: res.append(dict(i=i, status='unfinished')); continue
    ex = P.exact_signs(b['g'], tix)
    if ex is None: res.append(dict(i=i, status='zero_det')); continue
    fc = F.Face(ex, N, tix); t0 = time.time()
    g = int(I.game_dp(fc.A, fc.k, W.BT, W.WT))
    res.append(dict(i=i, status='done', k=fc.k, U0=int(fc.U0), ub=b['game'], game=g, ntaus=len(fc.taus), secs=round(time.time()-t0, 1)))
    print(i, res[-1], flush=True)
import collections
done = [r for r in res if r['status'] == 'done']
summ = dict(input=inp, N=N, n_todo=len(todo), n_done=len(done), game_hist=dict(collections.Counter(r['game'] for r in done)),
            U0_hist=dict(collections.Counter(r['U0'] for r in done)), kills=[r for r in done if r['game'] > 0],
            other=dict(collections.Counter(r['status'] for r in res if r['status'] != 'done')))
json.dump(dict(argv=sys.argv, summary=summ, results=res), open(outj, 'w'))
print('SUMMARY', json.dumps(summ))
