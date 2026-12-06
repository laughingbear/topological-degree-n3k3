# t6b_margins_variants.py -- k*(b) when singles (s=0) and pairs (s=2) are also allowed as parts, and the "without G5" claim (parts 1,3,4).
import functools, json
s = {1: lambda b: 0, 2: lambda b: 2, 3: lambda b: 2 * b - 1 and b + 1, 4: lambda b: b + 4, 5: lambda b: 2 * b + 3}
s[3] = lambda b: b + 1
def best(k, b, parts):
    @functools.lru_cache(None)
    def B(n):
        if n == 0: return 0
        c = [s[p](b) + B(n - p) for p in parts if p <= n and B(n - p) is not None]
        return max(c) if c else None
    return B(k)
def kstar(b, parts):
    ks = None
    for k in range(3, 2 * b + 20):
        bs = best(k, b, parts)
        if bs is None or bs - k * (k - 1) // 2 < 0: break
        ks = k
    return ks
rows = []
for b in (3, 4, 5, 6, 8, 10, 12, 20, 40, 100, 1000):
    rows.append({'b': b, 'k*_345': kstar(b, (3, 4, 5)), 'k*_12345': kstar(b, (1, 2, 3, 4, 5)), 'k*_134 (no G5)': kstar(b, (1, 3, 4)), '2b/3': round(2 * b / 3, 1), 'k*_34_no_singles': kstar(b, (3, 4))})
    print(rows[-1])
json.dump(rows, open('/home/claude/ref/logs/t6b_margins_variants.json', 'w'), indent=1)
