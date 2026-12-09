"""Referee's checker for Part A1: p306_certs_all_R6.json.
Usage: python3 -I check_A1.py path/to/p306_certs_all_R6.json
Statement (cols, pair (i,i'), form): hypotheses = full columns with their patterns (sinks at pattern rows, every other row
not a sink of either sign), + sinks of the free column at rows i, i', and  form A: rows i+1, i'-1 not - sinks /
form W: rows i-1, i'+1 (those inside 1..R) not - sinks.  Certificate: lemmas (sign proved by contradiction from hypotheses + earlier
lemmas by pure propagation over the listed items) and a final contradiction.  Then wrapper: every sink pattern of the free column
(rows -> +/./-) with gain >= 2, respecting H1 (no adjacent + sinks) and H2 (no + sink in a row that is a + sink of an adjacent full
column) is excluded by one of the certified pair statements.
"""
import sys, json, itertools
sys.path.insert(0, __import__("os").path.dirname(__file__))
from myprop import *

K = 3

def configs(R):
    j = R // 2
    out = [[g, None, g2] for g in range(j + 1) for g2 in range(j + 1)]
    out += [[0, j, None], [j, 0, None], [None, 0, j], [None, j, 0]]
    return out

def hyp_items(R, cols, i, i2, form):
    """returns dict label -> ('units', [...]) or ('clause', [...]) of allowed hypotheses"""
    H = {}
    fc = cols.index(None)
    for k in range(K):
        if cols[k] is None:
            continue
        P = full_pattern(R, cols[k])
        for r in range(1, R + 1):
            if r in P:
                H[('sink', k, r)] = ('units', sink_units(R, r, k, 1))
            else:
                H[('nonneg', k, r)] = ('clause', not_sink_clause(R, r, k, -1))
                H[('nonpos', k, r)] = ('clause', not_sink_clause(R, r, k, 1))
    for r in (i, i2):
        H[('sink', fc, r)] = ('units', sink_units(R, r, fc, 1))
    notneg = [i + 1, i2 - 1] if form == 'A' else [i - 1, i2 + 1]
    for r in notneg:
        if 1 <= r <= R:
            H[('nonneg', fc, r)] = ('clause', not_sink_clause(R, r, fc, -1))
    return H

def run_step(R, H, uses, given):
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

def check_cert(c):
    R, cols, (i, i2), form = c["R"], c["cols"], c["pair"], c["form"]
    if cols not in configs(R) or not (1 <= i < i2 <= R):
        return False, "bad config/pair"
    H = hyp_items(R, cols, i, i2, form)
    lem = [(tuple(t), s) for t, s in c["lemmas"]]
    steps = c["steps"]
    if len(steps) != len(lem) + 1:
        return False, "step count"
    for n, stp in enumerate(steps):
        given = lem[:n] + ([(lem[n][0], -lem[n][1])] if n < len(lem) else [])
        try:
            ok = run_step(R, H, stp["uses"], given)
        except ValueError as e:
            return False, str(e)
        if not ok:
            return False, f"step {n} does not reach a contradiction by propagation"
    return True, ""

def wrapper(R, certs):
    stm = {}
    for c in certs:
        stm.setdefault(tuple(c["cols"]), []).append((c["pair"][0], c["pair"][1], c["form"]))
    bad = []
    for cols in configs(R):
        fc = cols.index(None)
        adj = [k for k in (fc - 1, fc + 1) if 0 <= k < K]
        forbidden_plus = set()
        for k in adj:
            forbidden_plus |= full_pattern(R, cols[k])
        for p in itertools.product((1, 0, -1), repeat=R):
            if sum(p) < 2:
                continue
            plus = [r for r in range(1, R + 1) if p[r - 1] == 1]
            if any(r in forbidden_plus for r in plus):      # H2
                continue
            if any(b - a == 1 for a, b in zip(plus, plus[1:])):  # H1
                continue
            def neg(r):
                return 1 <= r <= R and p[r - 1] == -1
            excluded = False
            for a, b, fm in stm.get(tuple(cols), []):
                if p[a - 1] == 1 and p[b - 1] == 1:
                    if fm == 'A':
                        if not (neg(a + 1) or neg(b - 1)):
                            excluded = True
                    else:
                        if not (neg(a - 1) or neg(b + 1)):
                            excluded = True
                if excluded:
                    break
            if not excluded:
                bad.append((cols, p))
    return bad

if __name__ == "__main__":
    certs = json.load(open(sys.argv[1]))
    R = certs[0]["R"]
    allok = True; tot = 0
    seen = set()
    for c in certs:
        ok, why = check_cert(c)
        nrel = sum(len([u for u in s["uses"] if u[0] == 'GP']) for s in c["steps"])
        tot += nrel
        key = (tuple(c["cols"]), tuple(c["pair"]), c["form"])
        dup = key in seen; seen.add(key)
        print(f"cols {c['cols']} pair {c['pair']} form {c['form']}: lemmas {len(c['lemmas'])}, relations {nrel}: {'OK' if ok else 'REJECTED ' + why}{' DUPLICATE' if dup else ''}")
        allok &= ok
    print(f"{len(certs)} certificates, {tot} relation uses, all accepted: {allok}")
    bad = wrapper(R, certs)
    print(f"wrapper: {len(configs(R))} configurations, non-excluded free-column patterns of gain >= 2: {len(bad)}")
    for b in bad[:20]:
        print("  NOT EXCLUDED", b)
    print("A1 RESULT:", "CERTIFIED (two full columns => third column gain <= 1 at R=%d)" % R if allok and not bad else "NOT CERTIFIED")
