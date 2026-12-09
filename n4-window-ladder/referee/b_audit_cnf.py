# (b) Clause-level audit of encoding B's shipped CNFs. For each CNF w<word>.cnf:
#  1. map variables 1..C(n,4) to sorted 4-sets in lexicographic order (assumed; validated by step 2 matching exactly);
#  2. the 6-literal clauses over chi variables must EQUAL the set of clauses forbidding P1=P2=P3, computed here from the definition,
#     for every 6-set of {0..R} u {c,c+1} and the two shape sets, every column pair of the window (no more, no fewer);
#  3. each cell's state triple (sp, sn, sz): by brute force over its 5 chi vars + 3 state vars, the clauses on those variables
#     admit exactly sp = plus-sink, sn = minus-sink, sz = neither;
#  4. the clauses over a column's 18 state variables forbid exactly the 3^6 rows of gain != w[col];
#  5. every clause of the file is accounted for by 2-4.
import sys, itertools, glob, os, json

def sgn(t): return 1 if sum(1 for i in range(4) for j in range(i + 1, 4) if t[i] > t[j]) % 2 == 0 else -1

def audit(fn, R=6):
    word = os.path.basename(fn)[1:-4]; w = [int(c) for c in word]; K = len(w)
    lines = open(fn).read().split('\n'); hdr = lines[0].split(); nv, nc = int(hdr[2]), int(hdr[3])
    cls = [tuple(int(x) for x in l.split()[:-1]) for l in lines[1:] if l.strip()]
    assert len(cls) == nc
    C = [R + 2 + i for i in range(K + 1)]; pts = list(range(R + 2)) + C
    quads = list(itertools.combinations(pts, 4)); var = {q: i + 1 for i, q in enumerate(quads)}; nchi = len(quads)
    lit = lambda t, v: sgn(t) * v * var[tuple(sorted(t))]     # literal "chi(t) = v"
    # 2. expected relation clauses
    exp = set()
    for i in range(K):
        c, d = C[i], C[i + 1]
        sets = set(tuple(sorted(S)) for S in itertools.combinations(list(range(R + 1)) + [c, d], 6))
        sets |= {tuple(sorted((0, 1, R, R + 1, c, d))), tuple(sorted((0, R - 1, R, R + 1, c, d)))}
        for S in sets:
            for s, t in itertools.combinations(S, 2):
                a, b, cc, dd = [p for p in S if p not in (s, t)]
                T = [(s, t, a, b), (s, t, cc, dd), (s, t, a, cc), (s, t, b, dd), (s, t, a, dd), (s, t, b, cc)]
                for vals in itertools.product((1, -1), repeat=6):
                    P1 = vals[0] * vals[1]; P2 = -vals[2] * vals[3]; P3 = vals[4] * vals[5]
                    if P1 == P2 == P3: exp.add(frozenset(-lit(tt, v) for tt, v in zip(T, vals)))
    chi_cls = [c for c in cls if all(abs(l) <= nchi for l in c)]
    got = set(frozenset(c) for c in chi_cls)
    ok_rel = (got == exp); dup = len(chi_cls) - len(got)
    # 3. cell states: state vars are nchi+1.. in triples; recover owner cell by the clause [g, -sp]
    rest = [c for c in cls if any(abs(l) > nchi for l in c)]
    used = set()
    cell_ok = True; S = {}
    k = nchi
    for i in range(K):
        for r in range(1, R + 1):
            sp, sn, sz = k + 1, k + 2, k + 3; k += 3; S[(i, r)] = (sp, sn, sz)
            cell = (r, r + 1, C[i], C[i + 1]); reps = [tuple(0 if j == q else cell[j] for j in range(4)) for q in range(4)]
            cv = [var[tuple(sorted(x))] for x in [cell] + reps]; vs = cv + [sp, sn, sz]; vset = set(vs)
            mine = [c for c in rest if set(abs(l) for l in c) <= vset and any(abs(l) in (sp, sn, sz) for l in c)]
            for c in mine: used.add(c)
            for bits in itertools.product((1, -1), repeat=8):
                val = dict(zip(vs, bits))
                sat = all(any(val[abs(l)] * (1 if l > 0 else -1) == 1 for l in c) for c in mine)
                g = sgn(cell) * val[cv[0]]; rv = [sgn(x) * val[v] for x, v in zip(reps, cv[1:])]
                plus = g == 1 and all(x == -1 for x in rv); minus = g == -1 and all(x == 1 for x in rv)
                want = (val[sp] == 1) == plus and (val[sn] == 1) == minus and (val[sz] == 1) == (not plus and not minus)
                if sat != want: cell_ok = False
    # 4. row clauses
    row_ok = True
    for i in range(K):
        st = {v: (r, s) for r in range(1, R + 1) for v, s in zip(S[(i, r)], (1, -1, 0))}
        mine = [c for c in rest if len(c) == R and all(-l in st for l in c)]
        for c in mine: used.add(c)
        rows = set()
        for c in mine:
            d = {st[-l][0]: st[-l][1] for l in c}
            if len(d) != R: row_ok = False
            rows.add(tuple(d[r] for r in range(1, R + 1)))
        want = set(p for p in itertools.product((1, -1, 0), repeat=R) if sum(p) != w[i])
        if rows != want or len(mine) != len(want): row_ok = False
    unaccounted = len([c for c in rest if c not in used])
    return {"word": word, "vars": nv, "clauses": nc, "relation_clauses": len(chi_cls), "relations_equal_definition": ok_rel,
            "duplicate_relation_clauses": dup, "cell_states_exact": cell_ok, "gain_rows_exact": row_ok,
            "unaccounted_clauses": unaccounted, "state_vars_total_ok": nv == nchi + 3 * R * K}

if __name__ == "__main__":
    for fn in sorted(sum((glob.glob(d + "/w*.cnf") for d in sys.argv[1:]), [])):
        print(json.dumps(audit(fn)), flush=True)
