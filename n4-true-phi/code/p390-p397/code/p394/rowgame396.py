"""P396: row-decoupled game G_row (all X facets unpriced, all mu = 1) = sum of row chains; G_col by reversal.
usage: python3 rowgame396.py GROUPS PART NPARTS OUT.json LOG"""
import sys, os, json, time, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import common394 as C
I = C.I; W = C.W; Gr = C.F.Gr
def pos(fa): return fa['st'] if fa['kind'] == 'B' else (fa['s'], fa['s'] + 1)
def grow(vec, N):
    chi = W.FastChi(N, vec, C.tix(N)); G = I.build(chi); G['chi'] = chi; A = I.abstract(G); k = G['k']
    game = int(I.game_dp(A, k, W.BT, W.WT)); go = Gr.Game(A, k)
    Xs, Ys = [], collections.defaultdict(list)
    for Q in go.taus:
        f1, f2 = go.touch[Q]; p1, p2 = pos(A[f1]), pos(A[f2])
        if p1[0] == p2[0]: Ys[p1[0]].append(Q)
        else: assert p1[1] == p2[1]; Xs.append(Q)
    base = {Q: 0 for Q in Xs}; base.update({m: 1 for m in go.mus})
    rows = collections.defaultdict(list)
    for f in A: rows[pos(A[f])[0]].append(f)
    Rs = {}; lab = dict(base)
    for s, fs in sorted(rows.items()):
        best = None; bb = None
        for bits in itertools.product((0, 1), repeat=len(Ys[s])):
            L = dict(base); L.update(zip(Ys[s], bits)); v = sum(go.fcost(f, L) for f in fs)
            if best is None or v < best: best, bb = v, bits
        Rs[s] = int(best); lab.update(zip(Ys[s], bb))
    Grow = sum(Rs.values()); check = int(go.total(lab))
    return dict(k=k, game=game, Grow=Grow, Rs=[Rs[s] for s in sorted(Rs)], check_ok=(check == Grow))
def main(argv):
    groups, part, nparts, outj, logf = argv[0].split(','), int(argv[1]), int(argv[2]), argv[3], argv[4]
    L = open(logf, 'w'); t0 = time.time()
    def log(s): L.write(s + '\n'); L.flush(); print(s, flush=True)
    log('# command: python3 rowgame396.py ' + ' '.join(argv))
    items = C.load(groups)[part::nparts]; out = []
    for x in items:
        N = x['N']; a = grow(x['vec'], N); b = grow(C.reverse_vec(x['vec'], N, 1), N)
        assert a['game'] == b['game']
        out.append(dict(group=x['group'], name=x['name'], N=N, k=a['k'], game=a['game'], Grow=a['Grow'], Gcol=b['Grow'],
                        Rs=a['Rs'], Cs=b['Rs'], ok=a['check_ok'] and b['check_ok']))
    log('states %d; elapsed %.0f s' % (len(out), time.time() - t0)); L.close()
    json.dump(dict(argv=argv, rows=out), open(outj, 'w'))
if __name__ == '__main__':
    main(sys.argv[1:])
