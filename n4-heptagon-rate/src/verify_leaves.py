# P496 certificate checker (independent of tree.py / quot.py / cegar.py: imports only col9.py for the sign-variable table,
# the GP clauses and the sink literals; the gain counter and everything else is written here).
#
# Input: leaves.jsonl  (header {P, Q, FS, root}; then one line per leaf {cube: [lits on heptagon signs], phi: [[class, value], ...]}).
# Claim checked:  for every leaf and EVERY sign map on the 4-subsets of 9 points 0..8 that satisfies all 3-term GP relations and whose
#   heptagon signs satisfy the cube:      Q*gain - P + phi(class of J-state) - phi(class of K-state) <= 0,
#   class of a state = bit i set iff chi(FS[i] + (column point)) = +1;  phi = 0 for classes not listed.
# (1) the cubes are an exact partition of all 2^35 heptagon sign vectors (checked from the split structure);
# (2) per batch of leaves one CNF "some leaf of the batch has a violating sign map"; CaDiCaL must say UNSAT with a DRAT proof and
#     drat-trim must say "s VERIFIED".
# Usage: verify_leaves.py leaves.jsonl WORKDIR CADICAL DRATTRIM [BATCH=100] [FIRST=0] [LAST=all] [--keep]
import sys, os, json, subprocess, time, hashlib, itertools
from col9 import VAR, SETS, NX, HV, gp_clauses, sink_lits

def check_partition(cubes, root=()):
    """cubes: lists of literals in split order. True iff every cube starts with `root` and below it they are the leaves of a
    binary split tree (exact partition of the root cube)."""
    def rec(group, d):
        if len(group) == 1: return len(group[0]) == d
        if any(len(c) <= d for c in group): return False
        v = abs(group[0][d])
        if any(abs(c[d]) != v for c in group): return False
        pos = [c for c in group if c[d] > 0]; neg = [c for c in group if c[d] < 0]
        return bool(pos) and bool(neg) and rec(pos, d + 1) and rec(neg, d + 1)
    for c in cubes:
        if len({abs(l) for l in c}) != len(c) or any(abs(l) not in HV for l in c): return False
    root = list(root)
    if any(c[:len(root)] != root for c in cubes): return False
    return rec(cubes, len(root))

class CNF:
    def __init__(self):
        self.cl, _ = gp_clauses(); self.top = NX
        # sinks: P_r -> sink(+) at row r ;  sink(-) at row r -> N_r   (one-sided, as in the reviewed encoder ngon.py)
        lits = []
        Ps = []; Ns = []
        for r in range(1, 6):
            g, subs = sink_lits(r)
            P = self.new(); N = self.new(); Ps.append(P); Ns.append(N)
            self.cl.append([-P, g]); self.cl += [[-P, -s] for s in subs]
            self.cl.append([g] + [-s for s in subs] + [N])
        lits = Ps + [-n for n in Ns]
        # y[t][v] -> at least v of the first t literals are true (implications towards the inputs only)
        prev = {}
        for t, l in enumerate(lits, 1):
            cur = {}
            for v in range(1, t + 1):
                y = self.new(); cur[v] = y
                a = prev.get(v); b = prev.get(v - 1) if v > 1 else None
                if v == 1: self.cl.append([-y] + ([a] if a else []) + [l])
                else:
                    self.cl.append([-y] + ([a] if a else []) + [b]); self.cl.append([-y] + ([a] if a else []) + [l])
            prev = cur
        self.atl = prev            # atl[v] -> #P + #notN >= v, i.e. gain >= v - 5
        self.nbase = len(self.cl)
    def new(self):
        self.top += 1; return self.top
    def gain_ge(self, t):
        """literal that implies gain >= t; None if trivially true; 0 if impossible"""
        v = t + 5
        if v <= 0: return None
        if v > 10: return 0
        return self.atl[v]

def add_leaf(F, P, Q, FS, cube, phi):
    """adds the clauses of one leaf; returns the selector literal z with  z -> (heptagon in cube and the column is a violation)"""
    jl = [VAR[tuple(T) + (7,)] for T in FS]; kl = [VAR[tuple(T) + (8,)] for T in FS]
    phi = {int(c): int(v) for c, v in phi}; assert all(v > 0 for v in phi.values())
    vmax = max(phi.values()) if phi else 0
    z = F.new()
    for l in cube: F.cl.append([-z, l])
    mJ = {}
    for c in phi:
        m = F.new(); mJ[c] = m
        for i, x in enumerate(jl): F.cl.append([-m, x if c >> i & 1 else -x])            # m_c -> J-class = c
    aJ = {}
    for v in range(1, vmax + 1):
        a = F.new(); aJ[v] = a
        F.cl.append([-a] + [mJ[c] for c in phi if phi[c] >= v])                             # a_v -> phi(J-class) >= v
    bK = {}
    for u in range(0, vmax):
        b = F.new(); bK[u] = b
        for c in phi:
            if phi[c] > u: F.cl.append([-b] + [(-x if c >> i & 1 else x) for i, x in enumerate(kl)])   # b_u -> K-class != c
    opts = []
    for v in range(0, vmax + 1):
        for t in range(-5, 6):
            u = v + Q * t - P - 1          # violation with phi(J) >= v, gain >= t needs phi(K) <= u
            if u < 0: continue
            g = F.gain_ge(t)
            if g == 0: continue
            w = F.new(); opts.append(w)
            if v > 0: F.cl.append([-w, aJ[v]])
            if g is not None: F.cl.append([-w, g])
            if u < vmax: F.cl.append([-w, bK[u]])
    F.cl.append([-z] + opts)
    return z

def main():
    fn, wd, cad, dt = sys.argv[1:5]
    args = [a for a in sys.argv[5:] if not a.startswith('--')]; keep = '--keep' in sys.argv
    batch = int(args[0]) if len(args) > 0 else 100
    lines = [json.loads(l) for l in open(fn)]
    hdr = lines[0]; P, Q, FS = hdr['P'], hdr['Q'], hdr['FS']; root = hdr.get('root') or []; FSL = hdr.get('FSLIST') or [FS]
    leaves = [x for x in lines[1:] if 'cube' in x]; bad = [x for x in lines[1:] if 'cube' not in x]
    print(f"file {fn} sha256 {hashlib.sha256(open(fn,'rb').read()).hexdigest()}  rate {P}/{Q}  FS {FS}")
    print(f"leaves {len(leaves)}  other lines {len(bad)}")
    ok_part = check_partition([x['cube'] for x in leaves], root) and not bad
    print(f"cubes are an exact partition of the heptagon sign vectors satisfying root cube {root} (empty = all 2^35):", "OK" if ok_part else "FAILED")
    print("state-sign sets used:", {i: sum(1 for x in leaves if x.get('fs', 0) == i) for i in range(len(FSL))})
    vmax = max([v for x in leaves for c, v in x['phi']] + [0]); print("max phi over all leaves:", vmax, " => ", f"{Q}*gain(k columns) <= {P}*k + {vmax}")
    first = int(args[1]) if len(args) > 1 else 0; last = int(args[2]) if len(args) > 2 else len(leaves)
    os.makedirs(wd, exist_ok=True); log = open(os.path.join(wd, f'verify_{first}_{last}.log'), 'a')
    base = CNF(); nb = len(base.cl); topb = base.top; allok = ok_part; t0 = time.time(); nver = 0
    for b0 in range(first, last, batch):
        F = base; F.cl = F.cl[:nb]; F.top = topb
        zs = [add_leaf(F, P, Q, FSL[x.get('fs', 0)], x['cube'], x['phi']) for x in leaves[b0:min(b0 + batch, last)]]
        F.cl.append(zs)
        cnf = os.path.join(wd, f'b{b0}.cnf'); prf = os.path.join(wd, f'b{b0}.drat')
        with open(cnf, 'w') as f:
            f.write(f"p cnf {F.top} {len(F.cl)}\n"); f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in F.cl))
        sha = hashlib.sha256(open(cnf, 'rb').read()).hexdigest()
        r = subprocess.run([cad, '-q', cnf, prf], capture_output=True, text=True)
        res = 'UNSAT' if r.returncode == 20 else ('SAT' if r.returncode == 10 else f'rc{r.returncode}')
        ver = '-'
        if res == 'UNSAT':
            d = subprocess.run([dt, cnf, prf], capture_output=True, text=True)
            ver = 'VERIFIED' if 's VERIFIED' in d.stdout else 'NOT-VERIFIED'
        ok = res == 'UNSAT' and ver == 'VERIFIED'; allok = allok and ok; nver += len(zs) if ok else 0
        line = f"batch {b0}..{min(b0+batch,last)-1} leaves {len(zs)} vars {F.top} clauses {len(F.cl)} cnf-sha {sha[:16]} proof-bytes {os.path.getsize(prf) if os.path.exists(prf) else 0} {res} {ver} t={time.time()-t0:.0f}s"
        log.write(line + '\n'); log.flush()
        if not ok or (b0 // batch) % 20 == 0: print(line, flush=True)
        if not keep:
            for p in (cnf, prf):
                if os.path.exists(p): os.remove(p)
    print(f"RESULT leaves {first}..{last-1}: {nver} of {last-first} verified; partition {'OK' if ok_part else 'FAILED'}; ALL OK: {allok}; {time.time()-t0:.0f}s")
if __name__ == '__main__': main()
