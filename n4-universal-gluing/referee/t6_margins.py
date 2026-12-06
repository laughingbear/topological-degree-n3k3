# t6_margins.py -- referee's own arithmetic for section 4 (Theorem R, Corollaries R1, R2): savings s(p), best partition of a run of k into
# parts 3, 4, 5, the margin Delta(k, b), the largest k*(b) with the depth law for ALL k = 3..k*, and the closed forms claimed.
import json
g = {1: lambda b: b, 2: lambda b: 2 * b - 2, 3: lambda b: 2 * b - 1, 4: lambda b: 3 * b - 4, 5: lambda b: 3 * b - 3}
s = {p: (lambda b, p=p: p * b - g[p](b)) for p in g}
f = lambda b, h: h * b - h * (h - 1) // 2
import functools
def partitions(k, parts=(3, 4, 5)):
    """all multisets of parts summing to k (small k only)"""
    res = []
    def rec(rem, mn, cur):
        if rem == 0: res.append(tuple(cur)); return
        for p in parts:
            if p >= mn and p <= rem: rec(rem - p, p, cur + [p])
    rec(k, 0, []); return res
def best_saving(k, b, parts=(3, 4, 5)):
    """max over partitions of k into the parts of sum s(part), by dynamic programming (None if k has no partition)"""
    @functools.lru_cache(None)
    def B(n):
        if n == 0: return 0
        c = [s[p](b) + B(n - p) for p in parts if p <= n and B(n - p) is not None]
        return max(c) if c else None
    return B(k)
out = {'savings_check': {}, 'table': {}}
for b in (3, 4, 5, 6, 8, 10, 12, 20, 40, 100, 1000):
    out['savings_check'][b] = {p: s[p](b) for p in g}
assert all(out['savings_check'][b] == {1: 0, 2: 2, 3: b + 1, 4: b + 4, 5: 2 * b + 3} for b in out['savings_check']), 'savings formula'
print('savings s(1..5) = 0, 2, b+1, b+4, 2b+3 : OK')
# every k >= 3 splits into parts 3,4,5
assert all(best_saving(k, 5) is not None for k in range(3, 2000)); print('every k = 3..1999 splits into parts 3,4,5 : OK')
rows = []
for b in (3, 4, 5, 6, 8, 10, 12, 20, 40, 100, 1000):
    kstar = None; first_fail = None
    for k in range(3, 2 * b + 20):
        best = best_saving(k, b)
        delta = best - k * (k - 1) // 2          # S <= f_b(k) - delta
        if delta < 0 and first_fail is None: first_fail = k
        if first_fail is None: kstar = k
    closed = (4 * b + 11) // 5
    rows.append({'b': b, 'V': 2 * b + 3, 'k_star': kstar, 'first_k_failing': first_fail, '(4b+11)//5': closed, 'ratio': round(kstar / b, 3)})
    print(rows[-1])
out['table'] = rows
# the claimed table: k*(b) = 4, 5, 5, 5, 8, 10, 10, 16, 33, 81, 801 for b = 3, 4, 5, 6, 8, 10, 12, 20, 40, 100, 1000
claimed = dict(zip((3, 4, 5, 6, 8, 10, 12, 20, 40, 100, 1000), (4, 5, 5, 5, 8, 10, 10, 16, 33, 81, 801)))
out['claimed_table_matches'] = all(r['k_star'] == claimed[r['b']] for r in rows); print('claimed k*(b) table matches:', out['claimed_table_matches'])
# without G5 (parts 3,4 only)
rows34 = []
for b in (8, 10, 12, 20, 40, 100, 1000):
    kstar = None
    for k in range(3, 2 * b + 20):
        bs = best_saving(k, b, (3, 4)); best = bs if bs is not None else -10 ** 9
        if best - k * (k - 1) // 2 < 0: break
        kstar = k
    rows34.append({'b': b, 'k_star_34': kstar, 'ratio': round(kstar / b, 3), '2b/3': round(2 * b / 3, 1)})
out['parts34'] = rows34; print('parts 3,4 only:', rows34)
# Corollary R2 examples
ex = {}
ex['two 3-runs: 2(b+1) >= 15 <=> b >= 7 (V >= 17)'] = min(b for b in range(1, 50) if 2 * (b + 1) >= 15) == 7
ex['3-run + 2-run (h=5): b+1+2 >= 10 <=> b >= 7'] = min(b for b in range(1, 50) if b + 3 >= 10) == 7
ex['union of 5-runs, h = 5p: p(2b+3) >= h(h-1)/2 <=> h <= (4b+11)/5'] = all((h * (2 * b + 3) // 5 >= h * (h - 1) // 2) == (h <= (4 * b + 11) / 5) for b in range(4, 60) for h in range(5, 100, 5))
ex['all-5 asymptotic: k(2b+3)/5 >= k(k-1)/2 <=> k <= (4b+11)/5'] = all((k * (2 * b + 3) / 5 >= k * (k - 1) / 2) == (k <= (4 * b + 11) / 5) for b in range(1, 60) for k in range(1, 100))
# Theorem R numeric spot checks: bound hb - sum s vs f_b(h)
ex['R: 6-run (3+3) bound 4b-2 = f_b(6) - (2b-13)'] = all(6 * b - 2 * (b + 1) == f(b, 6) - (2 * b - 13) for b in range(3, 40))
ex['R: 7-run (3+4) bound 5b-5 = f_b(7) - (2b-16)'] = all(7 * b - (b + 1) - (b + 4) == f(b, 7) - (2 * b - 16) for b in range(3, 40))
ex['R: 5-run bound 3b-3 = f_b(5) - (2b-7)'] = all(5 * b - (2 * b + 3) == f(b, 5) - (2 * b - 7) for b in range(3, 40))
ex['R: 10-run (5+5) bound 6b-6 = f_b(10) - (4b-39)'] = all(10 * b - 2 * (2 * b + 3) == f(b, 10) - (4 * b - 39) for b in range(3, 40))
out['examples'] = ex; print(json.dumps(ex, indent=1))
json.dump(out, open('/home/claude/ref/logs/t6_margins.json', 'w'), indent=1)
