"""P394 step 0: path reversal i -> N-1-i (with g -> eps*g).
(0a) mirror symmetry of the two reviewed tables (exhaustive over their keys);
(0b) on states: face data mirrored, U0 and exact game equal.
usage: python3 rev394.py OUT.json LOG CENSUS_EVERY"""
import sys, os, json, time, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import common394 as C
I = C.I; W = C.W
BP = {'Xlo': 'Yup', 'Yup': 'Xlo', 'Xup': 'Ylo', 'Ylo': 'Xup'}
WF = {'a3': 'b4', 'b4': 'a3', 'a4': 'a4', 'b3': 'b3', 'Sl': 'Su', 'Su': 'Sl', 'Xup': 'Ylo', 'Ylo': 'Xup'}
def mb(S): return frozenset(BP[x] for x in S)
def mw(S): return frozenset(WF[x] for x in S)
def table_check(log):
    bt, wt = W.BT, W.WT; bad_b = [k for k in bt if (k[0], mb(k[1]), mb(k[2])) not in bt or bt[(k[0], mb(k[1]), mb(k[2]))] != bt[k]]
    bad_w = []
    for k in wt:
        m = (mw(k[0]), mw(k[1]), mw(k[2]), mw(k[3]), k[5], k[4])
        if m not in wt or wt[m] != wt[k]: bad_w.append(k)
    fixed_b = sum(1 for k in bt if (k[0], mb(k[1]), mb(k[2])) == k); fixed_w = sum(1 for k in wt if (mw(k[0]), mw(k[1]), mw(k[2]), mw(k[3]), k[5], k[4]) == k)
    log('(0a) block table: %d entries, %d not mirror-symmetric (%d self-mirror)' % (len(bt), len(bad_b), fixed_b))
    log('(0a) window table: %d entries, %d not mirror-symmetric (%d self-mirror)' % (len(wt), len(bad_w), fixed_w))
    for k in (bad_b + bad_w)[:10]: log('   bad key %s' % (k,))
    return len(bad_b), len(bad_w)
def facedata(vec, N):
    fc = C.F.Face(vec, N, C.tix(N)); A = fc.A; k = fc.k
    out = {}
    for f, fa in A.items():
        if fa['kind'] == 'B':
            out[('B', fa['st'])] = (fa['c'], frozenset((p, Q is not None) for p, Q in fa['ports'].items()))
        else:
            out[('W', fa['s'])] = (fa['tile'], fa['sing'], frozenset((p, Q is not None) for p, Q in fa['ports'].items()))
    game = int(I.game_dp(A, k, W.BT, W.WT))
    return fc, out, game
def mirror(fd, k):
    out = {}
    for key, v in fd.items():
        if key[0] == 'B':
            s, t = key[1]; out[('B', (k + 1 - t, k + 1 - s))] = (v[0], frozenset((BP[p], sh) for p, sh in v[1]))
        else:
            out[('W', k - key[1])] = (mw(v[0]), mw(v[1]), frozenset((WF[p], sh) for p, sh in v[2]))
    return out
def main(argv):
    outj, logf, every = argv[0], argv[1], int(argv[2]); L = open(logf, 'w'); t0 = time.time()
    def log(s): L.write(s + '\n'); L.flush(); print(s, flush=True)
    log('# command: python3 rev394.py ' + ' '.join(argv))
    nb, nw = table_check(log)
    items = C.load(('census', 'kill', 'bound', 'ref'))
    items = [x for x in items if x['group'] != 'census' or int(x['name'].split('#')[1]) % every == 0]
    tal = collections.Counter(); bad = []
    for x in items:
        N = x['N']; k = (N - 2) // 2
        fc, fd, game = facedata(x['vec'], N)
        for eps in (1, -1):
            v2 = C.reverse_vec(x['vec'], N, eps); fc2, fd2, game2 = facedata(v2, N)
            ok_face = (mirror(fd, k) == fd2); ok_u = (fc.U0 == fc2.U0); ok_g = (game == game2)
            runs_m = sorted(sorted(k - s for s in r) for r in fc.runs) == sorted(sorted(r) for r in fc2.runs)
            tal[(x['group'], eps, 'states')] += 1
            tal[(x['group'], eps, 'face')] += ok_face; tal[(x['group'], eps, 'U0')] += ok_u
            tal[(x['group'], eps, 'game')] += ok_g; tal[(x['group'], eps, 'runs')] += runs_m
            if not (ok_face and ok_u and ok_g and runs_m) and len(bad) < 20:
                bad.append(dict(name=x['name'], eps=eps, face=ok_face, U0=(fc.U0, fc2.U0), game=(game, game2), runs=runs_m))
    for g in ('census', 'kill', 'bound', 'ref'):
        for eps in (1, -1):
            n = tal[(g, eps, 'states')]
            if n: log('(0b) %-6s eps=%+d: states %d; face data mirrored %d; runs mirrored %d; U0 equal %d; exact game equal %d'
                      % (g, eps, n, tal[(g, eps, 'face')], tal[(g, eps, 'runs')], tal[(g, eps, 'U0')], tal[(g, eps, 'game')]))
    log('mismatches (first 20): %s' % bad)
    log('elapsed %.0f s' % (time.time() - t0)); L.close()
    json.dump(dict(argv=argv, tally={'|'.join(map(str, kk)): v for kk, v in tal.items()}, bad=bad, table_bad=[nb, nw]), open(outj, 'w'))
if __name__ == '__main__':
    main(sys.argv[1:])
