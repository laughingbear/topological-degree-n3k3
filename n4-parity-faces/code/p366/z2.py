"""P366 step 2: local discharging test in the zero-price accounting.
Per window W(s): local LP w_s (window alone; objective iota on its tile pairs, singletons weighted 1/2, except S(1) and S(k) weight 1).
nominal_s = 3 (3.5 for W(1) and W(k-1); 4 if k = 2).  Window deficit d_s = nominal_s - w_s (may be negative = excess).
Block excess e_f = cap(c) - 2 (cap(4) = 2).
Transport test (LP feasibility via scipy): can every positive excess be sent to deficits, under a rule R:
  'rowcol'   block (s,t) -> W(s) or W(t-1)            (along its row / column to the diagonal)
  'rowcol+B' as rowcol, plus -> deficit blocks in the same row or column
  'global'   any block -> any window or deficit block
Window excesses (d_s < 0) must also be sent (rowcol: to W(s-1), W(s+1); global: anywhere).
usage: python3 z2.py Z0.json OUT.log"""
import sys, os, json, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R
import numpy as np
from scipy.optimize import linprog

def window_values(g):
    N = len(g); k = (N - 2) // 2
    cp = R.crossing_pairs(g)
    out = []
    for s in range(1, k):
        a, b = 2*s - 1, 2*s + 2
        T = R.T_of(a, b); c = R.cycle_from_path(g, T)
        keys = [R.Qmask_of_edge(T, e) for e in c]
        obj = {}
        for (i, j) in [(2*s-1, 2*s+2), (2*s-1, 2*s+3), (2*s, 2*s+2), (2*s, 2*s+3)]:
            if (i, j) in cp:
                obj[R.S(i, j)] = R.iota(g, i, j)
        for (i, j), ss in (((2*s-1, 2*s+1), s), ((2*s+1, 2*s+3), s + 1)):
            if (i, j) in cp:
                w = 1.0 if ss in (1, k) else 0.5
                obj[R.S(i, j)] = w * R.iota(g, i, j)
        out.append(R.lp_value(obj, [keys]) if keys else 0.0)
    return out

def feasible(sources, sinks, allowed):
    """sources: {name: amount>0}; sinks: {name: cap>0}; allowed(src) -> list of sink names. LP feasibility."""
    if not sources:
        return True
    var = [(a, b) for a in sources for b in allowed(a) if b in sinks]
    if not var:
        return False
    A_eq = np.zeros((len(sources), len(var))); b_eq = np.array([sources[a] for a in sources])
    srcix = {a: i for i, a in enumerate(sources)}
    sinkix = {b: i for i, b in enumerate(sinks)}
    A_ub = np.zeros((len(sinks), len(var))); b_ub = np.array([sinks[b] for b in sinks])
    for v, (a, b) in enumerate(var):
        A_eq[srcix[a], v] = 1; A_ub[sinkix[b], v] = 1
    r = linprog(np.zeros(len(var)), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * len(var), method='highs')
    return r.status == 0

if __name__ == '__main__':
    res = json.load(open(sys.argv[1]))
    tally = collections.defaultdict(collections.Counter)
    examples = collections.defaultdict(list)
    for r in res:
        k = r['k']; V = r['V']
        g = [tuple(Fr(x) for x in v) for v in r['g']]
        w = window_values(g)
        nom = [3.0] * (k - 1)
        if k == 2:
            nom = [4.0]
        else:
            nom[0] += 0.5; nom[-1] += 0.5
        d = {('W', s + 1): nom[s] - w[s] for s in range(k - 1)}
        blk = {('B', b['s'], b['t']): (2 if b['c'] == 4 else b['c']) - 2 for b in r['blocks']}
        srcs = {x: v for x, v in blk.items() if v > 1e-9}
        srcs.update({x: -v for x, v in d.items() if v < -1e-9})
        sinks = {x: v for x, v in d.items() if v > 1e-9}
        sinks.update({x: -v for x, v in blk.items() if v < -1e-9})
        tally[V]['states'] += 1
        tally[V]['split sum <= k^2'] += (sum(blk.values()) - sum(d.values()) <= 1e-9)
        def rowcol(x, withB=False):
            if x[0] == 'B':
                s, t = x[1], x[2]
                out = [('W', s), ('W', t - 1)]
                if withB:
                    out += [y for y in sinks if y[0] == 'B' and (y[1] == s or y[2] == t)]
                return out
            s = x[1]
            return [('W', s - 1), ('W', s + 1)]
        def span(x):
            if x[0] == 'B':
                return [('W', u) for u in range(x[1], x[2])]
            s = x[1]
            return [('W', s - 1), ('W', s + 1)]
        def span2(x):
            if x[0] == 'B':
                return [('W', u) for u in range(x[1], x[2])]
            return [y for y in sinks if y[0] == 'W']
        rules = {'rowcol': lambda x: rowcol(x), 'rowcol+B': lambda x: rowcol(x, True), 'span': span, 'span+Wfree': span2,
                 'global': lambda x: list(sinks)}
        for name, rule in rules.items():
            ok = feasible(srcs, sinks, rule)
            tally[V][name] += ok
            if not ok and name == 'rowcol' and len(examples[V]) < 3 and sum(blk.values()) - sum(d.values()) <= 1e-9:
                examples[V].append(dict(U=r['U'], blocks={'%d,%d' % (b['s'], b['t']): b['c'] for b in r['blocks']},
                                        wdef=[round(d[('W', s + 1)], 3) for s in range(k - 1)]))
    with open(sys.argv[2], 'w') as fh:
        for V in sorted(tally):
            fh.write('V=%d %s\n' % (V, dict(tally[V])))
        for V in sorted(examples):
            for e in examples[V]:
                fh.write('rowcol failure V=%d %s\n' % (V, json.dumps(e)))
    print(open(sys.argv[2]).read())
