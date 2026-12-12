"""P377 step 4: single-face mutations of the abstract grid data on TIGHT states (game value 0).  Each mutation changes one face's
local type and keeps every shared-facet bit; the game is re-solved from the tables alone.
  B2 (no ports) -> isolated B3; B2 (with ports) -> B3 with the same ports (if that row exists in the block table);
  B4 -> B3 with no ports; B1 -> B2 with the same ports; window: one more tile crossing (if the rows exist in the window table).
usage: python3 mutate377.py OUT.log INPUT.json[,...] [--every n] [--seed n]"""
import sys, os, json, random, collections, copy
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import game377 as GM
ARGV = list(sys.argv)
if __name__ == '__main__':
    args = sys.argv[1:]; every = 1; seed = 5
    for flag in ('--every', '--seed'):
        if flag in args:
            i = args.index(flag); v = int(args[i + 1]); del args[i:i + 2]
            if flag == '--every': every = v
            else: seed = v
    outl, spec = args
    bt, wt = GM.load_tables(); rng = random.Random(seed)
    states = GM.PR.load(spec, every, 10 ** 9); tal = collections.Counter()
    for st in states:
        chi = GM.C.chirotope_of(st['g']) if 'g' in st else __import__('numpy').array(st['chi'], dtype='int8')
        N = len(st['g']) if 'g' in st else st['N']
        G = GM.F.build(chi, N); k = G['k']; V = N + 1
        faces = GM.abstract(G); g0, _ = GM.solve_game(faces, k, bt, wt)
        tal['V=%d game=%s' % (V, g0)] += 1
        if g0 > -1e-6:
            tests = [('B2(no ports)->isolated B3', lambda fc: fc['c'] == 2 and not fc['ports'], 3),
                     ('B2(ports)->B3 same ports', lambda fc: fc['c'] == 2 and fc['ports'] and (3, frozenset(fc['ports']), frozenset()) in bt, 3),
                     ('B4->B3 (no ports)', lambda fc: fc['c'] == 4, 3),
                     ('B1->B2 same ports', lambda fc: fc['c'] == 1 and (2, frozenset(fc['ports']), frozenset()) in bt, 2)]
            for name, cond, newc in tests:
                cands = [i for i, fc in enumerate(faces) if fc['kind'] == 'B' and cond(fc)]
                if cands:
                    i = rng.choice(cands); f2 = copy.deepcopy(faces); f2[i]['c'] = newc
                    g1, _ = GM.solve_game(f2, k, bt, wt)
                    tal['V=%d tight, %s: game<=0' % (V, name)] += g1 <= 1e-6; tal['V=%d tight, %s: n' % (V, name)] += 1
            cands = []
            for i, fc in enumerate(faces):
                if fc['kind'] != 'W': continue
                for nm in ('a3', 'a4', 'b3', 'b4'):
                    if nm in fc['tile']: continue
                    nt = fc['tile'] | {nm}
                    if all((nt, fc['sing'], frozenset(fc['ports']), frozenset(), sl, su) in wt for sl in (0, 1) for su in (0, 1)): cands.append((i, nt))
            if cands:
                i, nt = rng.choice(cands); f2 = copy.deepcopy(faces); f2[i]['tile'] = nt
                g1, _ = GM.solve_game(f2, k, bt, wt)
                tal['V=%d tight, window +1 tile crossing: game<=0' % V] += g1 <= 1e-6; tal['V=%d tight, window +1 tile crossing: n' % V] += 1
    with open(outl, 'w') as fh:
        fh.write('# command: python3 %s\n' % ' '.join(ARGV))
        for kk in sorted(tal): fh.write('%s: %s\n' % (kk, tal[kk]))
    print(open(outl).read())
