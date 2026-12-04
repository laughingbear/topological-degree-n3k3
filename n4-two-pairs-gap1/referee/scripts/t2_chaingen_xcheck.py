# t2_chaingen_xcheck.py -- white-box checks of the authors' chaingen.py, and entrywise comparison of its tables with the referee's.
# Usage: python3 -I t2_chaingen_xcheck.py CODEDIR REFDIR out.json level1.json level2.json
import sys, json, random
sys.path.insert(0, sys.argv[1]); sys.path.insert(1, sys.argv[2])
import chaingen as G, chain4_addendum15 as C4, tp
import ref, t3_chain as T
out = {}; U = (0, 1, 3, 4)
# 1. shape detection for many V
ok = True
for V in range(11, 61, 2):
    sh = G.Shape(V, U)
    ok &= sh.block == [V - 1, 0, 1, 2, 3, 4, 5] and sh.arc == list(range(6, V - 1)) and sh.fix_edges == [V - 1, 0, 1, 2, 3, 4] and sh.arc_edges == list(range(5, V - 1))
    ok &= sorted(s for e in sh.fix_edges for s in sh.edge_slots(e)) == sorted([(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (3, V - 1), (3, 0), (4, V - 1), (4, 0), (4, 1)])
    ok &= [len(sh.edge_slots(e)) for e in sh.arc_edges] == [3] + [4] * (V - 8) + [3]
    ok &= sorted(s for e in sh.fix_edges + sh.arc_edges for s in sh.edge_slots(e)) == sorted(tp.Enc(V, U).terms())
    ok &= sh.ROWS == [(0, 1, V - 1), (0, 1, 2), (2, 3, 4), (3, 4, 5)]
out['shape_ok_V11_59'] = bool(ok)
# 2. variable-id safety: bracket vars, slot vars, FIX-totalizer vars, weight-totalizer vars pairwise disjoint; assumption literals are totalizer outputs
def idcheck(V, free, edges, fixmin):
    sh = G.Shape(V, U); M = G.Model(sh, free, edges, 'cadical195', fixmin); E = M.E
    br = set(E.vid.values()); sl = set(x for pm in E.slots.values() for x in pm)
    ftv = set(abs(l) for c in M.ftot_clauses for l in c); encv = set(abs(l) for c in E.cl for l in c)
    totv = set(abs(l) for c in M.tot.cnf.clauses for l in c) if M.slots else set()
    fin = set(abs(l) for (p, m) in [E.slot(u, j) for e in sh.fix_edges for (u, j) in sh.edge_slots(e)] for l in (p, m))
    tin = set(abs(l) for (p, m) in M.slots for l in (p, m))
    r = (not br & sl) and encv <= br | sl and (ftv - fin).isdisjoint(br | sl) and (totv - tin).isdisjoint(br | sl | (ftv - fin)) and max(br | sl | ftv | totv) <= M._frozen
    r = r and (fixmin is None or abs(M.base[0]) in ftv - fin) and all(abs(v) in br for v in M.cube([(f, 1) for f in sh.FOURS]))
    r = r and all(abs(x) in br for p in free for x in M.state(sh.TRIPLES, p, 0))
    M.close(); return bool(r)
out['variable_ids_disjoint'] = all(idcheck(V, fr, ed, fm) for V in (11, 21, 25) for (fr, ed) in (((6,), [5]), ((V - 2,), [V - 2]), ((7, 8), [7]), ((), [V - 1, 0, 1, 2, 3, 4])) for fm in (None, 1, 2))
# 3. the FIX >= fixmin assumption really binds in every solve: under base, a model has FIX >= fixmin (decoded from slot literals); without base FIX < fixmin is reachable
def fixval(M, sh):
    mod = M.S.get_model(); val = lambda l: (mod[abs(l) - 1] > 0) == (l > 0)
    return sum(int(val(p)) - int(val(m)) for (p, m) in [M.E.slot(u, j) for e in sh.fix_edges for (u, j) in sh.edge_slots(e)])
b3 = True
for fm in (1, 2):
    sh = G.Shape(21, U)
    for (free, edges) in (((7, 8), [7]), ((6,), [5]), ((19,), [19])):
        M = G.Model(sh, free, edges, 'cadical195', fm); p0 = free[0]
        for q in range(16):                                              # every model found under base has FIX >= fixmin
            if M.S.solve(assumptions=M.base + M.state(sh.ROWS, p0, q)): b3 &= fixval(M, sh) >= fm
        nop = [-p for (p, m) in [M.E.slot(u, j) for e in sh.fix_edges for (u, j) in sh.edge_slots(e)]]   # 'no FIX slot is +1' => FIX <= 0
        b3 &= M.S.solve(assumptions=nop) and fixval(M, sh) <= 0          # reachable without base
        b3 &= not M.S.solve(assumptions=M.base + nop)                    # excluded with base
        b3 &= (M.maxweight(nop) == G.NEG)                                # and maxweight() itself applies base
        M.close()
out['fixmin_assumption_binds'] = bool(b3)
# 4. tables: chaingen (CaDiCaL, labels V=21, j=7) vs referee (CryptoMiniSat, labels V=23, j=10), entry by entry
def same(bits, cube, level):
    sh = G.Shape(21, U); at = lambda S: tuple(sorted(x % 21 for x in S))
    Tg = G.tables(sh, [at(t) for t in bits], cube=[(at(f), s) for f, s in cube], solver='cadical195', fixmin=level)
    L, W, R, _ = T.tables(23, 10, bits, 'cms', level=level, cube=cube); n = 1 << len(bits)
    g = lambda d, k: d.get(k, G.NEG)
    return all(Tg['L'][q] == g(L, q) and Tg['R'][q] == g(R, q) for q in range(n)) and all(Tg['W'][q][r] == g(W, (q, r)) for q in range(n) for r in range(n))
rows = [(-1, 0, 1), (0, 1, 2), (2, 3, 4), (3, 4, 5)]
out['tables_equal_rowbits_nocube'] = {str(l): same(rows, [], l) for l in (None, 1, 2)}
rng = random.Random(7); cmp = {}
for L, fn in ((1, sys.argv[4]), (2, sys.argv[5])):
    cases = json.load(open(fn))['cases']; idx = [i for i, c in enumerate(cases) if len(c['bits']) <= 6]; pick = rng.sample(idx, 12)
    cmp[str(L)] = {str(i): same([tuple(t) for t in cases[i]['bits']], [(tuple(f), s) for f, s in cases[i]['cube']], L) for i in pick}
out['tables_equal_sample_cases'] = cmp
# 5. chaingen.all_lengths against chain4's on the same tables (same target), and against a brute-force product up to n = 60
sh = G.Shape(21, U); Tg = G.tables(sh, list(sh.ROWS))
a = G.all_lengths(Tg, 4, lambda n: 2 * n, 4); c = C4.all_lengths(Tg, 'even', 0, n0=4)
out['all_lengths_same_as_chain4'] = (a['ok'], a['k0'], a['bounds']) == (c['ok'], c['k0'], c['bounds'])
out['brute_bounds_n4_60_le_2n'] = all(G.bound(Tg, n) <= 2 * n for n in range(4, 61, 2))
out['brute_bounds_odd_n_too'] = [[n, G.bound(Tg, n)] for n in (3, 5, 7)]
json.dump(out, open(sys.argv[3], 'w'), indent=1); print(json.dumps(out))
