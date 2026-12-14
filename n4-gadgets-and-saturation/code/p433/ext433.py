"""ext433.py (P433, T2b): every chirotope on N labels whose LEFT two-vertex end minor (labels 2..N-1) is the conic family member
C_t on N-2 labels (or its negative) and whose left band has exactly aL crossing pairs (default n-1, so U = B(n)+1).
  python ext433.py N t cap_seconds OUT.jsonl [aL]
For each: U, exact Phi, l_L, a_R, l_R, exact Phi(gamma_R); (SPLIT) at each end.  chi(012) = + ; both signs of the minor are run.
(The family is closed under the mirror x -> n-x, so the right end is the mirror image of this run.)"""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.environ.get('REF21', '/mnt/user-data/uploads/math-lab/referee-batch21/code'))
import p433lib as L
from enc21 import build, mask_of
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
N, t, cap, OUT = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]; n = N - 1
aL = int(sys.argv[5]) if len(sys.argv) > 5 else n - 1
def conic_mask(C, eps):
    M = len(C); pos = {v: k for k, v in enumerate(C)}; m = 0
    for a, b, c in itertools.combinations(range(M), 3):
        p = [pos[a], pos[b], pos[c]]; inv = sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j])
        if (-1 if inv % 2 else 1) * eps[a] * eps[b] * eps[c] < 0: m |= 1 << L.tbit(a, b, c)
    return m
M = N - 2; C = list(range(0, 2 * t + 1)) + list(range(M - 1, 2 * t, -1)); m0 = conic_mask(C, [(-1) ** i for i in range(M)])
base, tv, yv, nv = build(N); P = sorted(yv); lits = [yv[p] for p in P if p[0] <= 2]
c1 = CardEnc.atleast(lits=lits, bound=aL, top_id=nv, encoding=EncType.seqcounter)
c2 = CardEnc.atmost(lits=lits, bound=aL, top_id=c1.nv, encoding=EncType.seqcounter)
newtr = [tt for tt in tv if tt[0] <= 1]
Bn = L.B(n); t0 = time.time(); F_ = open(OUT, 'w'); tot = 0; complete = True
summ = dict(N=N, t=t, aL=aL, B=Bn, models=0, free=0, phi_gt_B=0, split_L_fail=0, split_both_fail=0, max_phi='0', min_split_margin=None, phi_hist={})
for mm in (m0, L.negate(m0, M)):
    cl = list(base) + c1.clauses + c2.clauses
    for x, y, z in itertools.combinations(range(M), 3):
        cl.append([-tv[(x + 2, y + 2, z + 2)] if (mm >> L.tbit(x, y, z)) & 1 else tv[(x + 2, y + 2, z + 2)]])
    s = Solver(name='cadical153', bootstrap_with=cl)
    while s.solve():
        if time.time() - t0 > cap: complete = False; break
        mdl = s.get_model(); m = mask_of(mdl, tv); s.add_clause([(-tv[tt] if mdl[tv[tt] - 1] > 0 else tv[tt]) for tt in newtr])
        ch = L.Chi(N, m); r = L.lp_exact(ch); assert r['val'] is not None
        bL = ch.band('L'); bR = ch.band('R'); assert len(bL) == aL
        lL = L.lp_exact(ch, {ch.pair[p]: ch.iota[ch.pair[p]] for p in bL})['val']; lR = L.lp_exact(ch, {ch.pair[p]: ch.iota[ch.pair[p]] for p in bR})['val']
        gL = L.Chi(M, L.restrict(m, range(2, N))); gR = L.Chi(M, L.restrict(m, range(0, N - 2)))
        pL = L.lp_exact(gL)['val']; pR = L.lp_exact(gR)['val']; assert None not in (lL, lR, pL, pR) and pL == gL.U == L.B(n - 2)
        sL = lL + pL; sR = lR + pR; mar = Bn - min(sL, sR)
        rec = dict(m=hex(m), U=ch.U, phi=str(r['val']), aL=aL, lL=str(lL), aR=len(bR), lR=str(lR), UR=gR.U, phiR=str(pR), margin=str(mar))
        F_.write(json.dumps(rec) + '\n'); summ['models'] += 1
        summ['free'] += (r['val'] == ch.U); summ['phi_gt_B'] += (r['val'] > Bn); summ['split_L_fail'] += (sL > Bn); summ['split_both_fail'] += (mar < 0)
        if r['val'] > L.F(summ['max_phi']): summ['max_phi'] = str(r['val'])
        if summ['min_split_margin'] is None or mar < L.F(summ['min_split_margin']): summ['min_split_margin'] = str(mar)
        summ['phi_hist'][str(r['val'])] = summ['phi_hist'].get(str(r['val']), 0) + 1
    s.delete()
    if not complete: break
summ['complete'] = complete; summ['sec'] = round(time.time() - t0, 1); F_.close()
print(json.dumps(summ), flush=True)
