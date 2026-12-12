"""P387 linear algebra: exact nullspace of the census feature matrix; rewritability tests.
usage: python3 null387.py PAT.json OUT.json LOG"""
import sys, os, json, collections, time
import numpy as np
P = 2147483629
def rref_mod(M, p):
    M = M.copy() % p; r = 0; piv = []
    rows, cols = M.shape
    for c in range(cols):
        if r == rows: break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        i = r + nz[0]
        if i != r: M[[r, i]] = M[[i, r]]
        inv = pow(int(M[r, c]), p - 2, p) if p > 2 else 1
        M[r] = (M[r] * inv) % p
        col = M[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr):
            M[nzr] = (M[nzr] - (col[nzr, None] * M[r][None, :]) % p) % p
        piv.append(c); r += 1
    return M[:r], piv
def ratrec(a, p):
    a %= p
    if a == 0: return (0, 1)
    r0, r1, s0, s1 = p, a, 0, 1; B = int((p // 2) ** 0.5)
    while r1 > B:
        q = r0 // r1; r0, r1 = r1, r0 - q * r1; s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) > B: return None
    return (r1 * (1 if s1 > 0 else -1), abs(s1))
def nullspace(G, p):
    R, piv = rref_mod(G, p); m = G.shape[1]; free = [c for c in range(m) if c not in set(piv)]; basis = []; fails = 0
    for f in free:
        v = {f: (1, 1)}
        for i, c in enumerate(piv):
            x = (-int(R[i, f])) % p
            if x:
                q = ratrec(x, p)
                if q is None: fails += 1; v = None; break
                v[c] = q
        if v is None: continue
        den = 1
        for (a, d) in v.values(): den = den * d // np.gcd(den, d)
        vec = {c: a * (den // d) for c, (a, d) in v.items()}
        g = 0
        for x in vec.values(): g = int(np.gcd(g, abs(x)))
        basis.append({c: x // g for c, x in vec.items()})
    return basis, len(piv), fails
def in_span(A, y, p):
    """is y in the column span of A over Q (tested mod p on the Gram matrix of [A y])"""
    Ay = np.concatenate([A, y[:, None]], axis=1)
    G1 = (A.T @ A); G2 = (Ay.T @ Ay)
    r1 = len(rref_mod(G1 % p, p)[1]); r2 = len(rref_mod(G2 % p, p)[1])
    return r1 == r2, r1, r2
if __name__ == '__main__':
    pf, outj, logf = sys.argv[1:4]
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); t0 = time.time()
    rows = json.load(open(pf))['rows']; cen = [r for r in rows if r['src'] == 'census']
    keys = sorted({kk for r in cen for kk in r['feat']}); cols = keys + ['one', 'k']; ci = {c: i for i, c in enumerate(cols)}
    def mat(rs):
        A = np.zeros((len(rs), len(cols)), dtype=np.int64); unseen = 0
        for i, r in enumerate(rs):
            for kk, v in r['feat'].items():
                if kk in ci: A[i, ci[kk]] = v
                else: unseen += 1
            A[i, ci['one']] = 1; A[i, ci['k']] = r['k']
        return A, unseen
    A, _ = mat(cen)
    reg = collections.Counter(c.split('|')[0] for c in keys)
    log.write('census rows %d, feature columns %d by region %s (+ one, k)\n' % (A.shape[0], len(keys), dict(reg))); log.flush()
    G = A.T @ A
    basis, rank, fails = nullspace(G % P, P)
    ok = sum(1 for v in basis if not np.any(A[:, list(v)] @ np.array(list(v.values()), dtype=np.int64)))
    log.write('(1) rank %d, nullity %d, reconstructed %d (fails %d), verified exactly on census %d (%.0fs)\n' % (rank, len(cols) - rank, len(basis), fails, ok, time.time() - t0))
    oth = {}
    for src in ('kill', 'random'):
        rs = [r for r in rows if r['src'] == src]
        if not rs: continue
        B, unseen = mat(rs); good = 0
        for v in basis:
            if not np.any(B[:, list(v)] @ np.array(list(v.values()), dtype=np.int64)): good += 1
        oth[src] = (len(rs), unseen, good)
        log.write('    out of sample %s: %d states (%d feature occurrences unseen in census); relations holding on all: %d/%d\n' % (src, len(rs), unseen, good, len(basis)))
    def regions(v): return sorted({(cols[c].split('|')[0] if '|' in cols[c] else cols[c]) for c in v})
    rc = collections.Counter(tuple(regions(v)) for v in basis)
    log.write('    relations by regions involved: %s\n' % sorted(rc.items(), key=lambda x: -x[1]))
    mixed = [v for v in basis if any(cols[c].startswith('U') for c in v) and any(cols[c].startswith(('L', 'D')) for c in v)]
    log.write('    relations linking upper and lower/diagonal features (in this basis): %d\n' % len(mixed))
    for v in mixed[:12]:
        log.write('      %s\n' % ' '.join('%+d*%s' % (x, cols[c]) for c, x in sorted(v.items(), key=lambda z: cols[z[0]])))
    log.flush()
    nonU = [i for i, c in enumerate(cols) if not c.startswith('U')]
    An = A[:, nonU]
    tg = {'b = n3iso - n1 - 2 n0': [r['b'] for r in cen], 'n3iso': [r['n3iso'] for r in cen], 'sum_B c': [r['sumc'] for r in cen],
          'sum_B (c - 2)': [r['sumc'] - 2 * r['nB'] for r in cen], 'U0': [r['U0'] for r in cen], 'sum e_R': [r['eR'] for r in cen],
          'b + sum e_R': [r['b'] + r['eR'] for r in cen]}
    res = {}
    for name, y in tg.items():
        y = np.array(y, dtype=np.int64)
        okq, r1, r2 = in_span(An, y, P)
        ok2, s1, s2 = in_span(An % 2, y % 2, 2)
        allc = in_span(A, y, P)[0]
        res[name] = dict(rewritable=okq, mod2=ok2, in_full_span=allc)
        log.write('(2) %-24s in span(all features): %s; rewritable without upper features over Q: %s (ranks %d/%d); mod 2: %s\n' % (name, allc, okq, r1, r2, ok2))
    log.write('elapsed %.0f s\n' % (time.time() - t0)); log.close()
    json.dump(dict(argv=sys.argv, cols=cols, rank=rank, basis=[{cols[c]: x for c, x in v.items()} for v in basis], tests=res, oos=oth), open(outj, 'w'))
    print(open(logf).read())
