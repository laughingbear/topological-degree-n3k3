"""P394 step 1: split the isolated-B3 load by end of the path (row 1 = g_0 end, column k = g_{N-1} end).
Splits D (diagonal), X (cross), L (lines), and the U0 split with regional nu4 (see prereg P394).
usage: python3 ends394.py GROUPS PART NPARTS OUT.json LOG      (GROUPS comma list of census,kill,bound,ref)"""
import sys, os, json, time, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import common394 as C
HALF = Fr(1, 2)
U = {3: 1, 1: -1, 0: -2, 2: 0, 4: 0}
def rho_pos(dr, dc): return Fr(1) if dr < dc else (Fr(0) if dr > dc else HALF)
def analyse(vec, N, want_nu=True):
    fc = C.F.Face(vec, N, C.tix(N)); A = fc.A; k = fc.k
    iso = []; sinks = []; brho = {}; U_R = -HALF; U_C = -HALF; n = collections.Counter()
    for f in fc.blocks:
        s, t = A[f]['st']; c = A[f]['c']; n[c] += 1; r = rho_pos(s - 1, k - t); brho[('B', f)] = r
        U_R += r * U[c]; U_C += (1 - r) * U[c]
        if c == 3 and not any(Q is not None for Q in A[f]['ports'].values()):
            pos = 'K' if (s == 1 and t == k) else ('R' if s == 1 else ('C' if t == k else 'I'))
            sub = '+'.join(sorted(A[f]['ports'])) or 'none'
            iso.append(dict(st=(s, t), pos=pos, sub=sub, rho=r))
        if c == 1: sinks.append(dict(ty='B1', cells=[(s, t)], w=1, rho=r))
        if c == 0: sinks.append(dict(ty='B0', cells=[(s, t)], w=2, rho=r))
    sum_e = 0; rruns = {}
    for ri, ss in enumerate(fc.runs):
        e = int(fc.c0[('R', ri)] - len(ss)); sum_e += e
        r = sum((rho_pos(s - 1, k - s - 1) for s in ss), Fr(0)) / len(ss); rruns[('R', ri)] = r
        U_R += r * e; U_C += (1 - r) * e
        if e != 0: sinks.append(dict(ty='R' if e < 0 else 'Rdem', cells=[(s, s + 1) for s in ss], w=-e, rho=r))
    assert U_R + U_C == fc.U0, (U_R, U_C, fc.U0)
    n3iso = len(iso); net = n[1] + 2 * n[0] - sum_e
    assert net == sum(x['w'] for x in sinks)
    out = dict(k=k, U0=int(fc.U0), n3iso=n3iso, net=net, Liso=net + 2 - n3iso, U_R=str(U_R), U_C=str(U_C),
               iso=[(x['st'], x['pos'], x['sub']) for x in iso])
    # split D
    lhs = sum((x['rho'] for x in iso), Fr(0)); rhs = sum((x['w'] * x['rho'] for x in sinks), Fr(0))
    out['D_row'] = str(rhs + 1 - lhs); out['D_col'] = str((net - rhs) + 1 - (n3iso - lhs))
    # split X
    TR = {x['st'][1] for x in iso if x['pos'] == 'R'}; SC = {x['st'][0] for x in iso if x['pos'] == 'C'}
    K = any(x['pos'] == 'K' for x in iso); nR = sum(x['pos'] == 'R' for x in iso); nC = sum(x['pos'] == 'C' for x in iso)
    def inR(s, t): return s == 1 or t in TR or (K and t == k)
    def inC(s, t): return t == k or s in SC or (K and s == 1)
    if nR + K: out['X_row'] = sum(x['w'] for x in sinks if any(inR(*q) for q in x['cells'])) + 1 - (nR + K)
    if nC + K: out['X_col'] = sum(x['w'] for x in sinks if any(inC(*q) for q in x['cells'])) + 1 - (nC + K)
    # split L
    def wl(x, line):
        if x['ty'] in ('B1', 'B0'):
            s, t = x['cells'][0]
            if (s, t) == (1, k): return x['w'] * HALF
            return x['w'] if ((s == 1) if line == 'row' else (t == k)) else 0
        return x['w'] if any(((q[0] == 1) if line == 'row' else (q[1] == k)) for q in x['cells']) else 0
    out['L_row'] = str(sum((wl(x, 'row') for x in sinks), Fr(0)) + 1 - (nR + HALF * K))
    out['L_col'] = str(sum((wl(x, 'col') for x in sinks), Fr(0)) + 1 - (nC + HALF * K))
    # U0 split with regional nu4
    if want_nu and (U_R > 0 or U_C > 0 or fc.U0 > 0):
        st = [s for s in fc.structures(4) if s[1] <= -2]
        rho = dict(brho); rho.update(rruns)
        def nu_in(side):
            sel = [s for s in st if all((rho[nd] if side == 'R' else 1 - rho[nd]) >= HALF for nd in s[2])]
            return fc.pack(sel, 'count', -2)[0] if sel else 0
        if U_R > 0: out['nuR'] = nu_in('R'); out['Ua_row'] = str(2 * out['nuR'] - U_R)
        if U_C > 0: out['nuC'] = nu_in('C'); out['Ua_col'] = str(2 * out['nuC'] - U_C)
        nu, sel = fc.pack(st, 'count', -2) if st else (0, [])
        aR = sum((sum((rho[nd] for nd in s[2]), Fr(0)) / len(s[2]) for s in sel), Fr(0))
        out['nu4'] = nu; out['Ub_row'] = str(2 * aR - U_R); out['Ub_col'] = str(2 * (nu - aR) - U_C)
        out['Cpp'] = 2 * nu - int(fc.U0)
    return out
def main(argv):
    groups, part, nparts, outj, logf = argv[0].split(','), int(argv[1]), int(argv[2]), argv[3], argv[4]
    L = open(logf, 'w'); t0 = time.time()
    def log(s): L.write(s + '\n'); L.flush(); print(s, flush=True)
    log('# command: python3 ends394.py ' + ' '.join(argv))
    items = C.load(groups); items = items[part::nparts]; rows = []
    for x in items:
        r = analyse(x['vec'], x['N']); r.update(group=x['group'], name=x['name'], N=x['N'])
        if x['g'] is not None: r['g'] = x['g']
        rows.append(r)
    log('states %d (groups %s, part %d/%d); elapsed %.0f s' % (len(rows), groups, part, nparts, time.time() - t0)); L.close()
    json.dump(dict(argv=argv, rows=rows), open(outj, 'w'))
if __name__ == '__main__':
    main(sys.argv[1:])
