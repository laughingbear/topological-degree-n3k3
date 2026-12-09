"""Referee's checker for Part A2: the 80 files p307_lazy_R6_<cols>_T<T>.jsonl.
Usage: python3 -I check_A2.py folder
(1) words: brute force over integer 5-words with letters in [-3,3] (and separately [-6,3]) with all 3-windows <= 7 and sum >= 12:
    each must lie in a family (S full, free sum >= 12-3|S|).  The family list is DERIVED here, not copied.
(2) configurations: for each family and each choice of full patterns g in 0..j for the columns of S such that adjacent full columns
    are {A,B} (H2), the file must exist and be complete.
(3) every statement refuted by propagation over listed items only; relations in the system; facts hypotheses of the statement.
(4) cover: every joint sink pattern of the free columns (cells -> +/./-) with total gain >= T contains a refuted partial pattern.
"""
import sys, json, itertools, os
sys.path.insert(0, os.path.dirname(__file__))
from myprop import *

K = 5
R = 6
j = 3

def derive_families():
    """families (S, T) such that every admissible word of sum >= 12 lies in one; derived by brute force:
    for each word, S = set of full columns, need free sum >= 12 - 3|S| (automatic).  We collect the minimal S's that occur."""
    fams = {}
    words = []
    for w in itertools.product(range(-6, 4), repeat=5):
        if sum(w) < 12 or any(sum(w[k:k + 3]) > 7 for k in range(3)):
            continue
        words.append(w)
        S = tuple(k + 1 for k in range(5) if w[k] == 3)
        fams[S] = 12 - 3 * len(S)
    return words, fams

def minimal_families(fams):
    """keep the inclusion-minimal S (a word with full set S' superset of S lies in the family of S too)"""
    Ss = list(fams)
    out = {}
    for S in Ss:
        if not any(set(S2) < set(S) for S2 in Ss):
            out[S] = fams[S]
    return out

def words_in_families(words, fams):
    bad = []
    for w in words:
        ok = any(all(w[s - 1] == 3 for s in S) and sum(w[k] for k in range(5) if k + 1 not in S) >= T for S, T in fams.items())
        if not ok:
            bad.append(w)
    return bad

def configs(fams):
    out = []
    for S, T in sorted(fams.items()):
        for gs in itertools.product(range(j + 1), repeat=len(S)):
            cols = [None] * K
            for s, g in zip(S, gs):
                cols[s - 1] = g
            ok = True
            for k in range(K - 1):
                if cols[k] is not None and cols[k + 1] is not None and {cols[k], cols[k + 1]} != {0, j}:
                    ok = False
            if ok:
                out.append((cols, T))
    return out

def hyp_items(cols, part):
    H = {}
    for k in range(K):
        if cols[k] is not None:
            P = full_pattern(R, cols[k])
            for r in range(1, R + 1):
                if r in P:
                    H[('sink', k, r)] = ('units', sink_units(R, r, k, 1))
                else:
                    H[('nonneg', k, r)] = ('clause', not_sink_clause(R, r, k, -1))
                    H[('nonpos', k, r)] = ('clause', not_sink_clause(R, r, k, 1))
    for (k, r), s in part.items():
        if cols[k] is not None or not (1 <= r <= R):
            raise ValueError("partial pattern on a full column or bad row")
        if s == '+':
            H[('sink', k, r)] = ('units', sink_units(R, r, k, 1))
        elif s == '-':
            H[('negsink', k, r)] = ('units', sink_units(R, r, k, -1))
        elif s == '.':
            H[('nonneg', k, r)] = ('clause', not_sink_clause(R, r, k, -1))
            H[('nonpos', k, r)] = ('clause', not_sink_clause(R, r, k, 1))
        else:
            raise ValueError("bad partial symbol")
    return H

def run_step(H, uses, given):
    # validate every use first (relation in the system, fact a hypothesis), then propagate
    for u in uses:
        if u[0] == 'GP':
            sig, rest = tuple(u[1]), tuple(u[2])
            if not in_system(R, K, sig + rest):
                raise ValueError(("relation outside system", u))
            if list(rest) != sorted(rest) or len(set(sig + rest)) != 6:
                raise ValueError(("malformed relation", u))
        elif (u[0], u[1], u[2]) not in H:
            raise ValueError(("fact is not a hypothesis", u))
    st = State()
    try:
        for t, s in given:
            st.set(tuple(t), s)
    except Contra:
        return True
    rels = []; clauses = []
    for u in uses:
        if u[0] == 'GP':
            sig, rest = tuple(u[1]), tuple(u[2])
            if not in_system(R, K, sig + rest):
                raise ValueError(("relation outside system", u))
            if list(rest) != sorted(rest) or len(set(sig + rest)) != 6:
                raise ValueError(("malformed relation", u))
            rels.append((sig, rest))
        else:
            key = (u[0], u[1], u[2])
            if key not in H:
                raise ValueError(("fact is not a hypothesis", u))
            kind, items = H[key]
            if kind == 'units':
                try:
                    for t, s in items:
                        st.set(t, s)
                except Contra:
                    return True
            else:
                clauses.append(items)
    return fixpoint(st, rels, clauses)

def node_ok(H, node, given, stats):
    cur = list(given)
    for lm in node["lemmas"]:
        t, s = tuple(lm["sign"][0]), lm["sign"][1]
        pr = lm["proof"]
        if "lemmas" in pr:
            stats['nested'] += 1
            ok = node_ok(H, pr, cur + [(t, -s)], stats)
        else:
            ok = run_step(H, pr["uses"], cur + [(t, -s)])
            stats['steps'] += 1
        if not ok:
            return False
        cur.append((t, s))
    stats['steps'] += 1
    return run_step(H, node["final"]["uses"], cur)

def statement_ok(c, cols, stats):
    if c["R"] != R or c["cols"] != cols:
        return False
    part = {(ci, r): s for ci, r, s in c["partial"]}
    if len(part) != len(c["partial"]):
        return False
    H = hyp_items(cols, part)
    if "tree" in c:
        stats['tree'] += 1
        return node_ok(H, c["tree"], [], stats)
    if c.get("failed") or len(c["steps"]) != len(c["lemmas"]) + 1:
        return False
    node = {"lemmas": [{"sign": l, "proof": c["steps"][n]} for n, l in enumerate(c["lemmas"])], "final": c["steps"][-1]}
    return node_ok(H, node, [], stats)

def cover_check(cols, T, parts):
    """exhaustive DFS over joint patterns of the free cells, column-major, pruned by max achievable gain.
    returns (True, nodes) if every pattern with gain >= T contains a refuted partial; else (False, witness)."""
    cells = [(k, r) for k in range(K) if cols[k] is None for r in range(1, R + 1)]
    idx = {c: n for n, c in enumerate(cells)}
    for p in parts:
        for c in p:
            if c not in idx:
                raise ValueError("partial pattern cell outside free cells")
    # partial patterns become checkable once their last cell (in our order) is assigned
    ready = [[] for _ in cells]
    for p in parts:
        last = max(idx[c] for c in p)
        ready[last].append(sorted(((idx[c], s) for c, s in p.items())))
    val = [None] * len(cells)
    nodes = 0
    N = len(cells)
    stack = [(0, 0)]
    # iterative DFS: assign cell n with sign choice
    def rec(n, gain):
        nonlocal nodes
        if gain + (N - n) < T:
            return None
        if n == N:
            return list(val)
        for s, d in (('+', 1), ('.', 0), ('-', -1)):
            val[n] = s; nodes += 1
            if any(all(val[a] == b for a, b in p) for p in ready[n]):
                continue
            w = rec(n + 1, gain + d)
            if w is not None:
                return w
        val[n] = None
        return None
    sys.setrecursionlimit(10000)
    w = rec(0, 0)
    return (w is None), (nodes if w is None else [(cells[n], w[n]) for n in range(N)])

if __name__ == "__main__":
    folder = sys.argv[1]
    words, fams_all = derive_families()
    fams = minimal_families(fams_all)
    if len(sys.argv) > 2 and sys.argv[2] == '--authors':
        fams = {(2,4,5):3, (1,4,5):3, (1,2,5):3, (1,2,4):3, (1,5):6, (1,4):6, (2,5):6}
        print("    using the authors' 7 families:", fams)
    print(f"(1) words: {len(words)} admissible 5-words (letters -6..3, sum>=12, 3-windows<=7)")
    print("    full-column sets occurring:", sorted(fams_all))
    print("    minimal families (S, T):", sorted(fams.items()))
    bad = words_in_families(words, fams)
    print("    words not in any minimal family:", bad)
    distinct = sorted(set(words))
    print("    distinct words:", ["".join(str(x) for x in w) for w in distinct])
    cfgs = configs(fams)
    print(f"(2) configurations (admissible full-pattern choices): {len(cfgs)}")
    allok = not bad
    nst = 0; stats_all = {'steps': 0, 'nested': 0, 'tree': 0}
    for cols, T in cfgs:
        fn = os.path.join(folder, f"p307_lazy_R{R}_" + '_'.join('x' if g is None else str(g) for g in cols) + f"_T{T}.jsonl")
        if not os.path.exists(fn):
            print("  MISSING", fn); allok = False; continue
        lines = [json.loads(l) for l in open(fn)]
        done = any(c.get("done") for c in lines)
        sts = [c for c in lines if not c.get("done")]
        parts = []; ok = done
        stats = {'steps': 0, 'nested': 0, 'tree': 0}
        for c in sts:
            try:
                good = statement_ok(c, cols, stats)
            except ValueError as e:
                good = False; print("   ERROR", e)
            if not good:
                ok = False; print("   REJECTED statement", c["partial"])
                continue
            parts.append({(ci, r): s for ci, r, s in c["partial"]})
        cov, info = cover_check(cols, T, parts)
        ok = ok and cov and len(parts) == len(sts)
        for k_ in stats: stats_all[k_] += stats[k_]
        print(f"  cols {cols} T={T}: {len(sts)} statements ({stats['tree']} tree), done-marker {done}, cover {'OK' if cov else 'FAILS: ' + str(info)} nodes={info if cov else '-'}: {'OK' if ok else 'REJECTED'}", flush=True)
        allok &= ok; nst += len(sts)
    print(f"statements {nst}, steps {stats_all['steps']}, nested lemma nodes {stats_all['nested']}, tree statements {stats_all['tree']}")
    print("A2 RESULT:", "CERTIFIED (given A1 and H1/H2: five consecutive columns gain <= 11 at R=6)" if allok else "NOT CERTIFIED")
