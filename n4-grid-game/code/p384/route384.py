"""P384 route evaluation.  route cost = min over face-disjoint families of partner paths (empty family included) of the exact game
cost with tau = 1 on the family's facets and mu re-optimised.  Partner paths: <= 4 shared facets; ends = B3 blocks, or window ports whose
exact window-chain change is -1; relays = blocks with table change 0 for the two path ports, or windows whose exact chain change for the
two ports is <= 0.  For U0 <= 0 the empty family already gives route cost <= 0 and the search is skipped (route reported as U0).
The family search stops early at the first family with cost <= 0 unless exhaustive=True."""
import sys, os, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p378'))
import walk378 as W, greedy379 as Gr, count380 as K
I = W.I
def win_chain_change(g, lab0, Qs):
    base, _ = Gr._wmin(g, lab0)
    l2 = dict(lab0)
    for Q in Qs: l2[Q] = 1
    v, _ = Gr._wmin(g, l2)
    return v - base
def candidates(g, lab0):
    A = g.A; out = []
    wcache = {}
    def wc(Qs):
        key = frozenset(Qs)
        if key not in wcache: wcache[key] = win_chain_change(g, lab0, Qs)
        return wcache[key]
    def end_ok(f, Q):
        fa = A[f]
        if fa['kind'] == 'B': return fa['c'] == 3
        return wc([Q]) == -1
    def relay_ok(f, Qin, Qout):
        fa = A[f]
        if fa['kind'] == 'B':
            names = {Q: n for n, Q in fa['ports'].items() if Q is not None}
            P_ = frozenset(fa['ports'])
            return W.BT[(fa['c'], P_, frozenset([names[Qin], names[Qout]]))] - W.BT[(fa['c'], P_, frozenset())] == 0
        return wc([Qin, Qout]) <= 0
    for labs, faces in K.paths(g, 4):
        if not (end_ok(faces[0], labs[0]) and end_ok(faces[-1], labs[-1])): continue
        if all(relay_ok(faces[i], labs[i - 1], labs[i]) for i in range(1, len(faces) - 1)):
            out.append((labs, faces))
    return out
def route_eval(vec, N, tix, exhaustive=False, cap=200000):
    chi = W.FastChi(N, vec, tix); G = I.build(chi); G['chi'] = chi; k = G['k']; A = I.abstract(G)
    g = Gr.Game(A, k)
    lab0 = g.mu_opt({l: 0 for l in g.taus}); U0 = int(g.total(lab0))
    res = dict(k=k, U0=U0)
    if U0 <= 0 and not exhaustive:
        res.update(route=U0, ncand=None, nfam=0, capped=False); return res, g
    cands = candidates(g, lab0)
    # order: shorter first
    cands.sort(key=lambda p: len(p[0]))
    best = U0; nfam = 0; capped = False; bestfam = []
    faces_of = [set(f) for _, f in cands]
    def cost(fam):
        l2 = dict(lab0)
        for j in fam:
            for Q in cands[j][0]: l2[Q] = 1
        v, _ = Gr.joint_total(g, l2); return int(v)
    stack = [((), set(), 0)]
    while stack:
        fam, used, start = stack.pop()
        if fam:
            nfam += 1
            c = cost(fam)
            if c < best: best, bestfam = c, list(fam)
            if best <= 0 and not exhaustive: break
            if nfam >= cap: capped = True; break
        for j in range(start, len(cands)):
            if not (faces_of[j] & used):
                stack.append((fam + (j,), used | faces_of[j], j + 1))
    res.update(route=best, ncand=len(cands), nfam=nfam, capped=capped,
               bestfam=[[sorted(map(sorted, cands[j][0]))] for j in bestfam])
    return res, g
