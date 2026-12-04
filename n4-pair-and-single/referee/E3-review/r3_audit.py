# r3_audit.py -- referee check R3: audit of the AUTHOR's models (tchain.Enc / chain3.Model), clause by clause.
#  (a) every relation clause of a chain3.Model is a clause of the full transfer instance (nothing outside the transfer family is used);
#  (b) every clause that is not a relation clause belongs to a full slot definition, and the slot literals agree with the facet
#      definition (my e3ref.facet_and_subs) -- so the slot rule g/h/r0/r1 of tchain is the refenc slot, for every fan and every edge;
#  (c) order type: after renaming labels to names (ym,y,x,xp,tm,t,tp, free points a, b) the COMPLETE clause set of each of the seven
#      kinds of model (fixed, 4 end models, 2 step models) is literally the same set at every instance tried, even and odd t, any j, any V.
#      Identical clause sets give identical tables for every cube and every choice of state bits.
# Run: python3 -I r3_audit.py <dir of e3ref.py> <author code dir>
import sys, itertools, json
sys.path.insert(0, sys.argv[1]); sys.path.insert(1, sys.argv[2])
import e3ref as R
import tchain as tc, chain3 as c3

def canon(M, free):
    """clause set of an author Model in names"""
    E = M.E; V, t = M.V, M.t; nm = {v: k for k, v in c3.lab(V, t).items()}
    for i, p in enumerate(free): nm[p] = 'ab'[i]
    name = {}
    for S4, i in E.vid.items(): name[i] = ('chi',) + tuple(sorted(nm[x] for x in S4))
    for (u, j), (p, m) in E.slots.items():
        fan = {0: 'fan0', 1: 'fan1', t: 'fant'}[u]; name[p] = ('P', fan, nm[j], nm[(j + 1) % V]); name[m] = ('M', fan, nm[j], nm[(j + 1) % V])
    assert len(name) == E.nv, 'unnamed variables'
    return frozenset(frozenset((1 if l > 0 else -1, name[abs(l)]) for l in c) for c in E.cl)

def kinds(V, t, j1, j2):
    n, m = t - 4, V - t - 3; out = {}
    out['fixed'] = ((), c3.FIX_EDGES(V, t))
    out['arc1-L'] = ((3,), [2]); out['arc1-R'] = ((t - 2,), [t - 2]); out['arc2-L'] = ((t + 2,), [t + 1]); out['arc2-R'] = ((V - 2,), [V - 2])
    if n >= 2: out['arc1-step'] = ((j1, j1 + 1), [j1])
    if m >= 2: out['arc2-step'] = ((j2, j2 + 1), [j2])
    return out

def relation_clauses_full(V, t):
    E = tc.Enc(V, t)
    for j in range(V): E.relations(set(E.F7) | {j, (j + 1) % V})
    inv = {i: S4 for S4, i in E.vid.items()}
    return frozenset(frozenset((1 if l > 0 else -1, inv[abs(l)]) for l in c) for c in E.cl)

def audit_instance(V, t, j1, j2):
    full = relation_clauses_full(V, t) if V <= 41 else None; res = {}   # (a) only for V <= 41 (memory); larger V: (b) and (c)
    for kind, (free, edges) in kinds(V, t, j1, j2).items():
        M = c3.Model(V, t, free, edges); E = M.E; M.close()
        inv = {i: S4 for S4, i in E.vid.items()}; aux = {v for pm in E.slots.values() for v in pm}
        rel = [c for c in E.cl if not any(abs(l) in aux for l in c)]; sl = [c for c in E.cl if any(abs(l) in aux for l in c)]
        relc = {frozenset((1 if l > 0 else -1, inv[abs(l)]) for l in c) for c in rel}
        assert full is None or relc <= full, (V, t, kind, 'relation outside the transfer family')
        # slot definitions: rebuild what the full definition must be from MY facet definition and compare as clause sets
        expect = set(); want = [(u, e % V) for e in edges for u in (0, 1, t) if e % V in R.fan_edges(V, u)]
        assert sorted(E.slots.keys()) == sorted(want), (V, t, kind, 'slot set differs from my derivation')
        for (u, j), (p, m) in E.slots.items():
            N = R.TWIST(u, t); g, subs = R.facet_and_subs(V, u, j)
            sv = lambda T: (R.perm_sign(T) * (-1 if len(set(T) & N) % 2 else 1), tuple(sorted(T)))
            A = [sv(g)] + [(-s, S4) for (s, S4) in map(sv, subs)]; assert len({S4 for _, S4 in A}) == 4
            lit = lambda s, S4: (s, S4); P = (1, ('P', u, j)); Pn = (-1, ('P', u, j)); Mv = (1, ('M', u, j)); Mn = (-1, ('M', u, j))
            for (s, S4) in A: expect.add(frozenset([Pn, (s, S4)])); expect.add(frozenset([Mn, (-s, S4)]))
            expect.add(frozenset([P] + [(-s, S4) for s, S4 in A])); expect.add(frozenset([Mv] + list(A)))
        auxn = {}
        for (u, j), (p, m) in E.slots.items(): auxn[p] = ('P', u, j); auxn[m] = ('M', u, j)
        got = {frozenset((1 if l > 0 else -1, auxn.get(abs(l)) or inv[abs(l)]) for l in c) for c in sl}
        assert got == expect, (V, t, kind, 'slot definition is not the full facet definition')
        res[kind] = {'relation_clauses': len(relc), 'slot_clauses': len(got), 'slots': len(E.slots), 'canon': canon(c3.Model(V, t, free, edges), free)}
    return res

if __name__ == '__main__':
    inst = [(21, 10, 3, 12), (21, 10, 7, 18), (11, 6, 3, 8), (9, 5, None, None), (11, 5, None, 7), (11, 7, 3, None), (13, 7, 4, 10), (13, 6, 3, 8), (15, 11, 6, None), (15, 10, 5, 12),
            (17, 8, 4, 13), (29, 16, 9, 22), (41, 22, 19, 38), (41, 5, None, 20), (41, 37, 30, None), (101, 50, 3, 98), (101, 51, 47, 53), (999, 400, 200, 700), (1001, 997, 500, None), (1001, 5, None, 998)]
    ref = {}; counts = {}
    for (V, t, j1, j2) in inst:
        r = audit_instance(V, t, j1 or 3, j2 or t + 2)
        for kind, d in r.items():
            if kind not in ref: ref[kind] = d['canon']; counts[kind] = {k: v for k, v in d.items() if k != 'canon'}; counts[kind]['instances'] = 0
            assert d['canon'] == ref[kind], ('ORDER TYPE FAILS', V, t, kind)
            counts[kind]['instances'] += 1
        print('instance', (V, t, j1, j2), 'kinds', sorted(r), ': relations inside the transfer family' if V <= 41 else ': (subset audit skipped, V > 41)', '; slots = full facet definitions; clause sets equal to the first instance', flush=True)
    print(json.dumps(counts, indent=1))
    print('R3: AUDIT PASSED on', len(inst), 'instances')
