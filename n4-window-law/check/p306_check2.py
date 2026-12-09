# P306: INDEPENDENT checker of p306_certs_all_R*.json - all two-full-column statements of one rung (imports nothing from the other
# project scripts; no SAT solver).  Usage: python3 p306_check2.py p306_certs_all_R6.json
# Conventions re-implemented here:  chi = sign on sorted 4-sets, alternating on ordered tuples.  Columns c0..c3 = R+2..R+5.
#  cell (r, col k) = (r, r+1, c_k, c_{k+1}), k = 0, 1, 2;  + sink: chi(cell) = +1 and the four 0-replacements (ordered) = -1.
#  three-term relation sigma=(s,t) on a<b<c<d:  T1 = chi(s,t,a,b)chi(s,t,c,d), T2 = -chi(s,t,a,c)chi(s,t,b,d), T3 = chi(s,t,a,d)chi(s,t,b,c)
#  are NOT all equal.  Allowed 6-sets: every 6-subset of {0..R} + {c,c+1}, and {0,1,R,R+1,c,c+1}, {0,R-1,R,R+1,c,c+1}  (c = c0, c1, c2).
#  full pattern g (0..j): + sinks in rows 1,3,..,2g-1 and 2g+2,..,2j; all other rows of that column are not sinks of either sign.
# A certificate step is accepted iff constraint propagation over ONLY the listed items reaches a contradiction from the given signs.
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
    for c in (c0, c0+1, c0+2):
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
def configs(R):
    j = R // 2; return [[g, None, g2] for g in range(j + 1) for g2 in range(j + 1)] + [[0, j, None], [j, 0, None], [None, 0, j], [None, j, 0]]
def check(path):
    certs = json.load(open(path)); okall = True; tot = 0
    for c in certs:
        R, cols, (i, i2), form = c["R"], c["cols"], c["pair"], c["form"]; fc = cols.index(None)
        notneg = [i+1, i2-1] if form == "A" else [r for r in (i-1, i2+1) if 1 <= r <= R]; lem = [(tuple(t), s) for t, s in c["lemmas"]]
        ok = len(c["steps"]) == len(lem) + 1 and cols in configs(R)
        for n, stp in enumerate(c["steps"]):
            for u in stp["uses"]:                                  # every fact used must be a hypothesis of the statement
                if u[0] == 'GP': continue
                kind, k, r = u
                if k == fc: ok &= (kind == 'sink' and r in (i, i2)) or (kind == 'nonneg' and r in notneg)
                else: Pk = pattern(R, cols[k]); ok &= (kind == 'sink' and r in Pk) or (kind in ('nonneg', 'nonpos') and r not in Pk and 1 <= r <= R)
            given = lem[:n] + ([(lem[n][0], -lem[n][1])] if n < len(lem) else [])
            ok &= run_step(R, [tuple(u) if u[0] != 'GP' else ('GP', u[1], u[2]) for u in stp["uses"]], given)
        okall &= bool(ok); nrel = sum(len([u for u in s["uses"] if u[0] == 'GP']) for s in c["steps"]); tot += nrel
        print(f"  columns {cols} pair ({i},{i2}) form {form}: {len(lem)} lemmas, {nrel} relation uses: {'OK' if ok else 'REJECTED'}")
    print(f"{path}: {len(certs)} certificates, {tot} relation uses in total, all accepted: {okall}"); return certs, okall
def wrapper(R, certs):
    """for every configuration: every pattern of the free column with gain >= 2, + sinks only in rows that do not sink in an adjacent
    full column, no two adjacent + sinks, is excluded by a certified pair statement"""
    stm = {}
    for c in certs: stm.setdefault(tuple(c["cols"]), []).append((c["pair"][0], c["pair"][1], c["form"]))
    bad = 0
    for cols in configs(R):
        fc = cols.index(None); adj = [k for k in (fc - 1, fc + 1) if 0 <= k <= 2]
        free = [r for r in range(1, R+1) if all(r not in pattern(R, cols[k]) for k in adj)]
        for p in itertools.product((-1, 0, 1), repeat=R):
            if sum(p) < 2: continue
            plus = [r for r in range(1, R+1) if p[r-1] == 1]; neg = lambda r: 1 <= r <= R and p[r-1] == -1
            if any(r not in free for r in plus) or any(b - a == 1 for a, b in zip(plus, plus[1:])): continue
            if any(p[a-1] == 1 and p[b-1] == 1 and not ((neg(a+1) or neg(b-1)) if fm == "A" else (neg(a-1) or neg(b+1))) for a, b, fm in stm.get(tuple(cols), [])): continue
            bad += 1
    print(f"wrapper at 2j = {R}: {len(configs(R))} configurations; free-column patterns of gain >= 2 not excluded: {bad}"); return bad == 0
if __name__ == "__main__":
    certs, ok = check(sys.argv[1]); R = certs[0]["R"]; w = wrapper(R, certs)
    print("RESULT:", f"at 2j = {R}: two full columns => the third column of the window has gain <= 1: CERTIFIED" if ok and w else "NOT certified")
