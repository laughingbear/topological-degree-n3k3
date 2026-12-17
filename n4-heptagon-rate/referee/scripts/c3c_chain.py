# C3(c): every edge of rate.c's exact per-H chain (W[s][s'] = max column gain, -128 = no transition) must satisfy the leaf
# inequality  2W - 3 + phi(cls s) - phi(cls s') <= 0  of the 3/2 leaf containing H. Also checks the 8/5 file (5W-8).
# Usage: c3c_chain.py DUMP HMASK
import sys, json, itertools, numpy as np
dump, hmask = sys.argv[1], int(sys.argv[2])
with open(dump, 'rb') as f:
    n = int(np.frombuffer(f.read(8), dtype=np.int64)[0])
    Js = np.frombuffer(f.read(8 * n), dtype=np.uint64)
    Wm = np.frombuffer(f.read(n * n), dtype=np.int8).reshape(n, n)
lexS = list(itertools.combinations(range(9), 4)); H7 = [S for S in lexS if max(S) <= 6]
TRI = list(itertools.combinations(range(7), 3))      # rate.c jvars order = lex 4-subsets containing 7 (not 8) = lex triples
def leaf_of(fn):
    L = [json.loads(l) for l in open(fn)]; hdr = L[0]; hits = []
    for i, x in enumerate(L[1:]):
        ok = True
        for l in x['cube']:
            b = H7.index(lexS[abs(l) - 1])
            if ((hmask >> b) & 1) != (1 if l > 0 else 0): ok = False; break
        if ok: hits.append((i, x))
    return hdr, hits
edges = Wm != -128
print(f"H {hmask}: states {n}, edges {int(edges.sum())}, max W {int(Wm[edges].max())}")
D = '/home/claude/review42/docs/p496work/runs/'
for fn in (D + 'cert32/leaves_3_2_pp.jsonl', D + 'cert32/leaves_3_2_pm.jsonl', D + 'cert85/leaves_8_5.jsonl'):
    hdr, hits = leaf_of(fn)
    if not hits: continue
    assert len(hits) == 1
    i, x = hits[0]; FS = hdr['FSLIST'][x.get('fs', 0)] if 'FSLIST' in hdr else hdr['FS']
    bits = [TRI.index(tuple(T)) for T in FS]
    cls = np.zeros(n, dtype=np.int64)
    for b, tb in enumerate(bits):
        cls |= (((Js >> np.uint64(tb)) & np.uint64(1)).astype(np.int64)) << b
    phi = {c: v for c, v in x['phi']}
    ph = np.array([phi.get(int(c), 0) for c in cls], dtype=np.int64)
    P, Q = hdr['P'], hdr['Q']
    val = Q * Wm.astype(np.int64) - P + ph[:, None] - ph[None, :]
    val = np.where(edges, val, -10 ** 6)
    mx = int(val.max()); ntight = int((val == 0).sum()); nviol = int((val > 0).sum())
    print(f"  {fn.split('/')[-1]} leaf #{i} (depth {len(x['cube'])}, fs {x.get('fs', 0)}, |FS| {len(FS)}): rate {P}/{Q}; "
          f"max over all edges of Q*W - P + phi - phi' = {mx}; violations {nviol}; tight edges {ntight}; classes used {len(set(cls.tolist()))}")
