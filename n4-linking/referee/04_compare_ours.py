"""Comparison with the authors' code (run AFTER the referee's own results were obtained).
Usage: python3 04_compare_ours.py <dir of ours/> <cyclic_systems.json>
Only the function lk_numeric is taken from ours/lkcheck.py (its source text is extracted and executed
unchanged, because the module itself cannot be imported: it needs wsat.py, verify_exact.py and absolute
paths that are not in the archive).
"""
import sys, ast, json, itertools
import numpy as np
from lib import gale_facets, hull_facets

src = open(sys.argv[1] + "/lkcheck.py").read()
tree = ast.parse(src)
fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "lk_numeric")
ns = {"np": np}
exec(compile(ast.Module(body=[fn], type_ignores=[]), "ours/lkcheck.py", "exec"), ns)
their_lk = ns["lk_numeric"]

def chart_det(seed):
    """det(B1,B2,B3,N) for the chart built in their lk_numeric: +1 = orientation preserving for S^3 as in section 2."""
    rng = np.random.default_rng(seed); N = rng.normal(size=4); N /= np.linalg.norm(N)
    Q, _ = np.linalg.qr(np.column_stack([N, rng.normal(size=(4, 3))])); B = Q[:, 1:]
    return float(np.linalg.det(np.column_stack([B, N])))

print("their chart: det(B1,B2,B3,N) by seed:", {s: round(chart_det(s)) for s in range(12)})
data = json.load(open(sys.argv[2]))
print()
print("published systems (natural labelling = a cyclic order, see 03_published.txt); referee: lk = +2*deg")
print(" N  deg   their lk_numeric for seed = 0..11   (seed 0 is their default)")
for key in ("7", "9", "11", "13"):
    e = data[key]; V = e["N"]
    C = [[e["C"][r][v] for r in range(4)] for v in range(V)]
    vals = [their_lk(C, seed=s) for s in range(12)]
    print(f"{V:2d} {e['deg']:4d}  ", [float(v) for v in vals])
    for s, v in enumerate(vals):
        assert round(float(v)) == round(chart_det(s)) * 2 * e["deg"], (s, v)
print("=> in every case  their value = det(B1,B2,B3,N) * 2 * deg : the sign is the handedness of the random chart.")

print()
print("their recovery of the cyclic order ('pairs lying in the maximal number of facets'):")
for V in range(6, 15):
    F = gale_facets(V)
    cnt = {}
    for f in F:
        for e2 in itertools.combinations(f, 2):
            cnt[e2] = cnt.get(e2, 0) + 1
    mx = max(cnt.values())
    deg = {v: 0 for v in range(V)}
    for (a, b), c in cnt.items():
        if c == mx:
            deg[a] += 1; deg[b] += 1
    print(f"  V = {V:2d}: max count {mx}; pairs attaining it: {sum(c == mx for c in cnt.values())} (cycle has {V});"
          f" works: {all(x == 2 for x in deg.values())}")
