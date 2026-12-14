"""P395: peeling one end. game(N) <= game(N-2) + R1 (row-1 chain), and the mirror from the last end via reversal.
usage: python3 peel395.py GROUPS CENSUS_EVERY PART NPARTS OUT.json LOG"""
import sys, os, json, time, random, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import common394 as C
I = C.I; W = C.W; Gr = C.F.Gr
def peel_vec(vec, N):
    T = C.tix(N); T2 = C.tix(N - 2); out = vec[:len(T2)].copy()
    for (a, b, c), i in T2.items(): out[i] = vec[T[(a + 2, b + 2, c + 2)]]
    return out
def game_of(vec, N):
    chi = W.FastChi(N, vec, C.tix(N)); G = I.build(chi); G['chi'] = chi; A = I.abstract(G); k = G['k']
    return A, k, int(I.game_dp(A, k, W.BT, W.WT))
def peel(vec, N, rng):
    A, k, g = game_of(vec, N); A2, k2, g2 = game_of(peel_vec(vec, N), N - 2)
    go = Gr.Game(A, k); gn = Gr.Game(A2, k2)
    row = [f for f in A if (A[f]['kind'] == 'W' and A[f]['s'] == 1) or (A[f]['kind'] == 'B' and A[f]['st'][0] == 1)]
    Y = [frozenset({0, 1, 2, 2 * t + 1}) for t in range(2, k)]; Y = [q for q in Y if q in go.taus]
    X = [frozenset({2, 2 * t - 1, 2 * t, 2 * t + 1}) for t in range(3, k + 1)]; X = [q for q in X if q in go.taus]
    def mp(l): return frozenset(x + 2 for x in l) if isinstance(l, frozenset) else ('mu', l[1] + 1)
    mapped = {mp(l) for l in gn.labs}
    extra = set(go.labs) - mapped - set(Y) - set(X) - {('mu', 2)}
    missing = mapped - set(go.labs)
    mism = 0
    for _ in range(2):
        Ln = {l: rng.randint(0, 1) for l in gn.labs}; Lo = {mp(l): v for l, v in Ln.items()}
        Lo.update({q: 0 for q in X}); Lo[('mu', 2)] = 1; Lo.update({q: rng.randint(0, 1) for q in Y})
        mism += (go.total(Lo) != gn.total(Ln) + sum(go.fcost(f, Lo) for f in row))
    best = None
    for bits in itertools.product((0, 1), repeat=len(Y)):
        Lo = {q: 0 for q in X}; Lo[('mu', 2)] = 1; Lo.update(zip(Y, bits))
        v = sum(go.fcost(f, Lo) for f in row)
        best = v if best is None else min(best, v)
    return dict(game=g, gP=g2, R=int(best), mism=mism, extra=len(extra), missing=len(missing), nY=len(Y))
def main(argv):
    groups, every, part, nparts, outj, logf = argv[0].split(','), int(argv[1]), int(argv[2]), int(argv[3]), argv[4], argv[5]
    L = open(logf, 'w'); t0 = time.time(); rng = random.Random(395)
    def log(s): L.write(s + '\n'); L.flush(); print(s, flush=True)
    log('# command: python3 peel395.py ' + ' '.join(argv))
    items = C.load(groups)
    items = [x for x in items if (x['N'] - 2) // 2 >= 5 and (x['group'] != 'census' or int(x['name'].split('#')[1]) % every == 0)]
    items = items[part::nparts]; rows = []
    for x in items:
        N = x['N']; first = peel(x['vec'], N, rng); last = peel(C.reverse_vec(x['vec'], N, 1), N, rng)
        assert first['game'] == last['game']
        r = dict(group=x['group'], name=x['name'], N=N, k=(N - 2) // 2, game=first['game'],
                 gP1=first['gP'], R1=first['R'], gPk=last['gP'], Rk=last['R'],
                 mism=first['mism'] + last['mism'], lab_extra=first['extra'] + last['extra'], lab_missing=first['missing'] + last['missing'])
        rows.append(r)
    log('states %d; elapsed %.0f s' % (len(rows), time.time() - t0)); L.close()
    json.dump(dict(argv=argv, rows=rows), open(outj, 'w'))
if __name__ == '__main__':
    main(sys.argv[1:])
