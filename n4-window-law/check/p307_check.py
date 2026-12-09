# P307: INDEPENDENT checker for the five-column law at rung 3 (2j = 6): reads the p307_lazy_R6_*_T*.jsonl files of the current folder.
# Imports nothing from the other project scripts; no SAT solver.  Usage: python3 p307_check.py [folder]
# Conventions:  chi = sign on sorted 4-sets, alternating on ordered tuples.  Column vertices c_0..c_5 = R+2..R+7; column k (0..4) has the
#  cells (r, r+1, c_k, c_{k+1}), r = 1..R.  + sink: chi(cell) = +1 and its four 0-replacements (ordered) = -1; - sink: all five opposite.
#  three-term relation sigma=(s,t) on a<b<c<d: chi(s,t,a,b)chi(s,t,c,d), -chi(s,t,a,c)chi(s,t,b,d), chi(s,t,a,d)chi(s,t,b,c) NOT all equal.
#  Allowed 6-sets: every 6-subset of {0..R} + {c,c+1} and {0,1,R,R+1,c,c+1}, {0,R-1,R,R+1,c,c+1}, for c = c_0..c_4.
#  Full pattern g (0..j): + sinks in rows 1,3,..,2g-1 and 2g+2,..,2j, every other row of that column not a sink of either sign.
# What is checked:
#  (1) WORDS: every integer word of length 5 (letters -6..3) with all three-column windows <= 7 and sum >= 12 lies in a family
#      "columns S full, free columns gain >= 12 - 3|S| in total";
#  (2) for every family and every admissible choice of full patterns (adjacent full columns = the two checkerboards) there is a complete file;
#  (3) every statement (a partial sink pattern of the free columns) is refuted: lemmas by contradiction, each step by constraint
#      propagation over ONLY the listed relations / facts, every relation in the system, every fact a hypothesis;
#  (4) COVER: every joint sink pattern of the free columns with total gain >= T contains a refuted partial pattern (exhaustive search).
KCOLS = 5
import sys, json, itertools
def perm_sign(t):
    return 1 if sum(1 for a in range(4) for b in range(a+1, 4) if t[a] > t[b]) % 2 == 0 else -1
class St:
    def __init__(self): self.val = {}; self.bad = False
    def get(self, t):
        v = self.val.get(tuple(sorted(t)));  return None if v is None else v * perm_sign(t)
    def put(self, t, s):
        k = tuple(sorted(t)); s = s * perm_sign(t)
        if k in self.val:
            if self.val[k] != s: self.bad = True
            return False
        self.val[k] = s; return True
def allowed(R, six):
    c0 = R + 2; six = set(six)
    for c in range(c0, c0 + KCOLS):
        if six <= set(range(R+1)) | {c, c+1}: return True
        if six == {0, 1, R, R+1, c, c+1} or six == {0, R-1, R, R+1, c, c+1}: return True
    return False
def gp_step(st, sig, rest):
    s, t = sig; a, b, c, d = rest
    T = [((s,t,a,b), (s,t,c,d), 1), ((s,t,a,c), (s,t,b,d), -1), ((s,t,a,d), (s,t,b,c), 1)]
    vals = [(st.get(x), st.get(y), k) for x, y, k in T]; terms = [None if (x is None or y is None) else x*y*k for x, y, k in vals]
    known = [z for z in terms if z is not None]
    if len(known) == 3:
        if terms[0] == terms[1] == terms[2]: st.bad = True
        return False
    if len(known) == 2 and known[0] == known[1]:
        n = terms.index(None); x, y, k = T[n]; vx, vy = st.get(x), st.get(y)
        if (vx is None) == (vy is None): return False            # two unknown signs in the open term: nothing forced
        want = -known[0] * k                                      # the open term must differ from the two equal ones
        return st.put(y, want * vx) if vy is None else st.put(x, want * vy)
    return False
def cell(R, r, k): c = R + 2 + k; G = (r, r+1, c, c+1); return G, [G[:b] + (0,) + G[b+1:] for b in range(4)]
def clause_step(st, lits):          # lits: list of (tuple, wanted sign); at least one must hold
    unk = []
    for t, s in lits:
        v = st.get(t)
        if v == s: return False
        if v is None: unk.append((t, s))
    if not unk: st.bad = True; return False
    return st.put(*unk[0]) if len(unk) == 1 else False
def run_step(R, uses, given):
    st = St()
    for t, s in given: st.put(tuple(t), s)
    items = []
    for u in uses:
        if u[0] == 'GP':
            sig, rest = tuple(u[1]), tuple(u[2]); assert allowed(R, sig + rest), ("relation outside the system", u); assert list(rest) == sorted(rest)
            items.append(('gp', sig, rest))
        else:
            kind, k, r = u; G, subs = cell(R, r, k)
            if kind == 'sink': st.put(G, 1); [st.put(x, -1) for x in subs]
            elif kind == 'negsink': st.put(G, -1); [st.put(x, 1) for x in subs]
            elif kind == 'nonneg': items.append(('cl', [(G, 1)] + [(x, -1) for x in subs]))
            elif kind == 'nonpos': items.append(('cl', [(G, -1)] + [(x, 1) for x in subs]))
            else: raise ValueError(u)
    changed = True
    while changed and not st.bad:
        changed = False
        for it in items:
            if (gp_step(st, it[1], it[2]) if it[0] == 'gp' else clause_step(st, it[1])): changed = True
            if st.bad: break
    return st.bad
def pattern(R, g): j = R // 2; return set([2*t + 1 for t in range(g)] + [2*t for t in range(g + 1, j + 1)])
FAMILIES = [((2, 4, 5), 3), ((1, 4, 5), 3), ((1, 2, 5), 3), ((1, 2, 4), 3), ((1, 5), 6), ((1, 4), 6), ((2, 5), 6)]
def words_ok():
    bad = 0
    for w in itertools.product(range(-6, 4), repeat=5):
        if sum(w) < 12 or any(sum(w[k:k+3]) > 7 for k in range(3)): continue
        if not any(all(w[s-1] == 3 for s in S) and sum(w[k] for k in range(5) if k + 1 not in S) >= T for S, T in FAMILIES): bad += 1
    return bad == 0
def configs(R):
    j = R // 2; out = []
    for S, T in FAMILIES:
        for gs in itertools.product(range(j + 1), repeat=len(S)):
            cols = [None] * KCOLS
            for s, g in zip(S, gs): cols[s - 1] = g
            if any(cols[k] is not None and cols[k+1] is not None and {cols[k], cols[k+1]} != {0, j} for k in range(KCOLS - 1)): continue
            out.append((cols, T))
    return out
def facts_ok(R, cols, part, uses):
    for u in uses:
        if u[0] == 'GP': continue
        kind, k, r = u
        if cols[k] is None:
            want = {'sink': '+', 'negsink': '-', 'nonneg': '.', 'nonpos': '.'}.get(kind)
            if part.get((k, r)) != want: return False
        else:
            Pk = pattern(R, cols[k])
            if not ((kind == 'sink' and r in Pk) or (kind in ('nonneg', 'nonpos') and r not in Pk and 1 <= r <= R)): return False
    return True
def step_ok(R, cols, part, stp, given):
    return facts_ok(R, cols, part, stp["uses"]) and run_step(R, [tuple(u) if u[0] != 'GP' else ('GP', u[1], u[2]) for u in stp["uses"]], given)
def node_ok(R, cols, part, node, given):
    cur = list(given)
    for lm in node["lemmas"]:
        t, s = tuple(lm["sign"][0]), lm["sign"][1]; pr = lm["proof"]
        ok = node_ok(R, cols, part, pr, cur + [(t, -s)]) if "lemmas" in pr else step_ok(R, cols, part, pr, cur + [(t, -s)])
        if not ok: return False
        cur.append((t, s))
    return step_ok(R, cols, part, node["final"], cur)
def statement_ok(c):
    R, cols = c["R"], c["cols"]; part = {(ci, r): s for ci, r, s in c["partial"]}
    if any(cols[ci] is not None or not (1 <= r <= R) or s not in '+-.' for (ci, r), s in part.items()): return False
    if "tree" in c: return node_ok(R, cols, part, c["tree"], [])
    if c.get("failed") or len(c["steps"]) != len(c["lemmas"]) + 1: return False
    node = {"lemmas": [{"sign": l, "proof": c["steps"][n]} for n, l in enumerate(c["lemmas"])], "final": c["steps"][-1]}
    return node_ok(R, cols, part, node, [])
def cover_ok(R, cols, T, parts):
    cells = [(ci, r) for ci in range(KCOLS) if cols[ci] is None for r in range(1, R + 1)]; pos = {k: n for n, k in enumerate(cells)}
    bylast = [[] for _ in cells]
    for p in parts: bylast[max(pos[k] for k in p)].append(p)
    val = {}; count = [0]
    def rec(n, gain):
        if gain + (len(cells) - n) < T: return True
        if n == len(cells): return False                      # a pattern of gain >= T that contains no refuted partial pattern
        k = cells[n]
        for s, d in (('+', 1), ('.', 0), ('-', -1)):
            val[k] = s; count[0] += 1
            if any(all(val[a] == b for a, b in p.items()) for p in bylast[n]): continue
            if not rec(n + 1, gain + d): return False
        del val[k]; return True
    return rec(0, 0), count[0]
if __name__ == "__main__":
    import os, time
    folder = sys.argv[1] if len(sys.argv) > 1 else "."; R = 6; t0 = time.time(); allok = words_ok(); print("(1) words:", "OK" if allok else "FAILED")
    nst = 0; nrel = 0; nfile = 0
    for cols, T in configs(R):
        fn = os.path.join(folder, f"p307_lazy_R{R}_" + '_'.join('x' if g is None else str(g) for g in cols) + f"_T{T}.jsonl")
        if not os.path.exists(fn): print("  MISSING", fn); allok = False; continue
        lines = [json.loads(l) for l in open(fn)]; sts = [c for c in lines if not c.get("done")]; ok = any(c.get("done") for c in lines); parts = []
        for c in sts:
            if c["cols"] != cols or c["R"] != R or not statement_ok(c): ok = False; continue
            parts.append({(ci, r): s for ci, r, s in c["partial"]})
        cov, nodes = cover_ok(R, cols, T, parts); ok = ok and cov and len(parts) == len(sts); allok &= ok; nst += len(sts); nfile += 1
        print(f"  columns {cols} free gain >= {T}: {len(sts)} statements, cover search {nodes} nodes: {'OK' if ok else 'REJECTED'} [{time.time()-t0:.0f}s]", flush=True)
    print(f"files {nfile} of {len(configs(R))}, statements {nst}")
    print("RESULT:", "at 2j = 6, given the three-column law: five consecutive columns gain at most 11: CERTIFIED" if allok else "NOT certified")
