"""P387 linear algebra, rigorous version (replaces null387.py, whose mod-2 test used the Gram matrix, invalid over GF(2)).
(1) Exact nullspace over Q of the feature matrix A (rows = chosen sources): Gauss mod p on G = A^T A gives r_p <= rank_Q(A); the
    nullspace basis is rationally reconstructed and every vector verified exactly (A v = 0 over the integers); if #verified =
    #cols - r_p then rank_Q(A) = r_p exactly.
(2) Rewritability of a target y without upper features: B = a column basis of A_nonU (pivots of the mod-p RREF of its Gram); solve
    G_B x = B^T y mod p.  Residual y^T y - y^T B x != 0 mod p proves y is NOT in span_Q(B) (G_B invertible mod p, so x is the reduction
    of the unique rational solution); residual 0: reconstruct x, verify B x = y exactly over the integers (then YES, with the identity).
(3) The same over GF(2) by direct elimination of bit-mask columns (no Gram).
usage: python3 null387b.py PAT.json OUT.json LOG SOURCES(comma list of census,kill,random) [CENSUS_INDEX.json]
CENSUS_INDEX.json (optional): keep only the census rows with these indices (e.g. the states that come from coordinates)."""
import sys, os, json, collections, time
import numpy as np
from fractions import Fraction as Fr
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
        M[r] = (M[r] * pow(int(M[r, c]), p - 2, p)) % p
        col = M[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr): M[nzr] = (M[nzr] - (col[nzr, None] * M[r][None, :]) % p) % p
        piv.append(c); r += 1
    return M, piv
def ratrec(a, p):
    a %= p
    if a == 0: return Fr(0)
    r0, r1, s0, s1 = p, a, 0, 1; B = int((p // 2) ** 0.5)
    while r1 > B:
        q = r0 // r1; r0, r1 = r1, r0 - q * r1; s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) > B: return None
    return Fr(r1, s1)
def intvec(fr):
    den = 1
    for x in fr.values(): den = den * x.denominator // np.gcd(den, x.denominator)
    v = {c: int(x * den) for c, x in fr.items()}; g = 0
    for x in v.values(): g = int(np.gcd(g, abs(x)))
    return {c: x // g for c, x in v.items() if x}
def exact_zero(A, v):
    idx = list(v); return not np.any(A[:, idx].astype(object).dot(np.array([v[c] for c in idx], dtype=object)))
def nullspace(A, p=P):
    G = (A.T @ A) % p
    R, piv = rref_mod(G, p); m = A.shape[1]; ps = set(piv); basis = []; fails = 0
    for f in [c for c in range(m) if c not in ps]:
        fr = {f: Fr(1)}; okk = True
        for i, c in enumerate(piv):
            x = (-int(R[i, f])) % p
            if x:
                q = ratrec(x, p)
                if q is None: okk = False; break
                fr[c] = q
        if not okk: fails += 1; continue
        v = intvec(fr)
        if exact_zero(A, v): basis.append(v)
        else: fails += 1
    return basis, piv, fails
def rewrite(Ab, ys, p=P):
    """Ab: integer basis columns (full column rank); ys: dict name -> int vector.  Returns name -> (status, identity or None)"""
    G = (Ab.T @ Ab) % p; r = G.shape[0]
    rhs = np.stack([(Ab.T @ y) % p for y in ys.values()], axis=1)
    M, piv = rref_mod(np.concatenate([G, rhs], axis=1), p)
    assert piv[:r] == list(range(r)), 'G_B singular mod p'
    out = {}
    for j, (nm, y) in enumerate(ys.items()):
        x = M[:r, r + j]
        res = (int(y.astype(object).dot(y.astype(object))) - int((Ab.T @ y).astype(object).dot(x.astype(object)))) % p
        if res: out[nm] = ('NO (proved: residual != 0 mod p)', None); continue
        fr = {}
        okk = True
        for i in range(r):
            if x[i]:
                q = ratrec(int(x[i]), p)
                if q is None: okk = False; break
                fr[i] = q
        if okk:
            lhs = sum((Ab[:, i].astype(object) * q for i, q in fr.items()), np.zeros(Ab.shape[0], dtype=object))
            if all(lhs[t] == y[t] for t in range(len(y))): out[nm] = ('YES (verified exactly)', fr); continue
        out[nm] = ('UNDECIDED (residual 0 mod p, reconstruction failed)', None)
    return out
def gf2_rank(cols):
    basis = {}
    for v in cols:
        while v:
            h = v.bit_length() - 1
            if h in basis: v ^= basis[h]
            else: basis[h] = v; break
    return len(basis), basis
def gf2_in_span(basis, y):
    while y:
        h = y.bit_length() - 1
        if h not in basis: return False
        y ^= basis[h]
    return True
def bits(col):
    return int(''.join('1' if x % 2 else '0' for x in col[::-1]), 2) if len(col) else 0
if __name__ == '__main__':
    pf, outj, logf, srcs = sys.argv[1:5]; srcs = srcs.split(',')
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); t0 = time.time()
    allrows = json.load(open(pf))['rows']
    if len(sys.argv) > 5:
        keep = set(json.load(open(sys.argv[5]))['idx']); ci_ = 0; filt = []
        for r in allrows:
            if r['src'] == 'census':
                if ci_ in keep: filt.append(r)
                ci_ += 1
            else: filt.append(r)
        allrows = filt
        log.write('census rows restricted by %s: %d kept\n' % (sys.argv[5], len(keep)))
    rows = [r for r in allrows if r['src'] in srcs]
    keys = sorted({kk for r in rows for kk in r['feat']}); cols = keys + ['one', 'k']; ci = {c: i for i, c in enumerate(cols)}
    A = np.zeros((len(rows), len(cols)), dtype=np.int64)
    for i, r in enumerate(rows):
        for kk, v in r['feat'].items(): A[i, ci[kk]] = v
        A[i, ci['one']] = 1; A[i, ci['k']] = r['k']
    reg = collections.Counter(c.split('|')[0] for c in keys)
    log.write('sources %s: rows %d, feature columns %d by region %s (+ one, k)\n' % (srcs, len(rows), len(keys), dict(reg))); log.flush()
    basis, piv, fails = nullspace(A)
    exact = (len(basis) == len(cols) - len(piv))
    log.write('(1) rank_p %d; verified relations %d (fails %d); nullity over Q %s (%.0fs)\n' % (len(piv), len(basis), fails,
              ('= %d exactly' % len(basis)) if exact else 'between %d and %d' % (len(basis), len(cols) - len(piv)), time.time() - t0))
    kr = [r for r in allrows if r['src'] not in srcs]
    if kr:
        held = 0; evaluable = 0
        for v in basis:
            ok_all = True; ev = True
            for r in kr:
                if any(kk not in ci for kk in r['feat']): ev = False; continue
                s = sum(x * (r['feat'].get(cols[c], 0) if cols[c] not in ('one', 'k') else (1 if cols[c] == 'one' else r['k'])) for c, x in v.items())
                if s: ok_all = False
            held += ok_all
        log.write('    other rows (%s): %d; relations holding on every evaluable other row: %d/%d\n' % (sorted({r['src'] for r in kr}), len(kr), held, len(basis)))
    def regions(v): return tuple(sorted({(cols[c].split('|')[0] if '|' in cols[c] else cols[c]) for c in v}))
    log.write('    relations by regions involved: %s\n' % sorted(collections.Counter(regions(v) for v in basis).items(), key=lambda x: -x[1]))
    mixed = [v for v in basis if any(cols[c].startswith('U') for c in v) and any(cols[c].startswith(('L', 'D')) for c in v)]
    log.write('    relations linking upper and lower/diagonal features (this basis): %d; with upper only: %d; lower/diag only: %d\n' % (len(mixed),
              sum(1 for v in basis if all(cols[c].startswith('U') or cols[c] in ('one', 'k') for c in v)),
              sum(1 for v in basis if not any(cols[c].startswith('U') for c in v))))
    for v in sorted(basis, key=len)[:15]:
        log.write('      [%d terms] %s\n' % (len(v), ' '.join('%+d*%s' % (x, cols[c]) for c, x in sorted(v.items(), key=lambda z: cols[z[0]]))))
    log.flush()
    nonU = [i for i, c in enumerate(cols) if not c.startswith('U')]
    An = A[:, nonU]
    _, pivn = rref_mod((An.T @ An) % P, P)
    Bcols = [nonU[i] for i in pivn]; Ab = A[:, Bcols]
    ys = {'b = n3iso - n1 - 2 n0': [r['b'] for r in rows], 'n3iso': [r['n3iso'] for r in rows], 'sum_B c': [r['sumc'] for r in rows],
          'sum_B (c - 2)': [r['sumc'] - 2 * r['nB'] for r in rows], 'b + sum e_R': [r['b'] + r['eR'] for r in rows], 'U0': [r['U0'] for r in rows]}
    ys = {k_: np.array(v, dtype=np.int64) for k_, v in ys.items()}
    rw = rewrite(Ab, ys)
    log.write('(2) column basis of the non-upper features: %d of %d\n' % (len(Bcols), len(nonU)))
    colsn = [bits(A[:, i]) for i in nonU]
    r2, b2 = gf2_rank(colsn)
    res = {}
    for nm, (st, fr) in rw.items():
        m2 = gf2_in_span(dict(b2), bits(ys[nm]))
        res[nm] = dict(Q=st, GF2=m2)
        log.write('    %-24s over Q: %s; mod 2: %s\n' % (nm, st, 'rewritable' if m2 else 'NOT rewritable'))
        if fr:
            terms = sorted(((cols[Bcols[i]], q) for i, q in fr.items()), key=lambda z: z[0])
            log.write('      identity: %s = %s\n' % (nm, ' '.join('%s*%s' % (q, c) for c, q in terms)))
            res[nm]['identity'] = [(c, str(q)) for c, q in terms]
    log.write('    GF(2) rank of the non-upper columns %d\n' % r2)
    log.write('elapsed %.0f s\n' % (time.time() - t0)); log.close()
    json.dump(dict(argv=sys.argv, cols=cols, rank_p=len(piv), basis=[{cols[c]: x for c, x in v.items()} for v in basis], tests=res), open(outj, 'w'))
    print(open(logf).read())
