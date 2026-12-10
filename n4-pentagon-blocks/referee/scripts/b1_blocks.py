#!/usr/bin/env python3
"""Referee: B1 block accounting and arithmetic, V = 7..400, from the cell set itself (not from the formula).
For each V: cells (i,j), 1<=i, i+2<=j<=V-2.  Block t = rows 3t+1..3t+3 (t < B = floor((V-4)/3)); tail = remaining rows.
Per block: full columns = columns j with all three rows present -> bound k_t + 1 (Theorem 26.2, needs k_t >= 1);
           partial columns: each column with <3 cells of the block -> bound 1 per column (1 cell, or 2 adjacent cells).
Tail: bound = number of columns touched (adjacent-rows bound per column).  Total compared with floor((V-4)(V+1)/6).
"""
from collections import defaultdict
def U_formula(V): return (V - 4) * (V + 1) // 6
def U_from_cells(V):
    cells = [(i, j) for i in range(1, V - 3) for j in range(i + 2, V - 1)]
    B = (V - 4) // 3; total = 0; detail = []
    for t in range(B):
        rows = {3 * t + 1, 3 * t + 2, 3 * t + 3}; bycol = defaultdict(list)
        for (i, j) in cells:
            if i in rows: bycol[j].append(i)
        full = [j for j, r in bycol.items() if len(r) == 3]; partial = [j for j, r in bycol.items() if len(r) < 3]
        k = len(full); assert k >= 1, (V, t)
        assert full == list(range(3 * t + 5, V - 1)) and sorted(partial) == [3 * t + 3, 3 * t + 4]
        assert len(bycol[3 * t + 3]) == 1 and sorted(bycol[3 * t + 4]) == [3 * t + 1, 3 * t + 2]
        # the two cells of column 3t+4 are in adjacent rows: bound 1; column 3t+3: one cell: bound 1
        bound = (k + 1) + 2; assert bound == V - 3 * t - 3
        total += bound; detail.append((t, k, bound))
    tail_rows = [i for i in range(3 * B + 1, V - 3)]; r = (V - 4) % 3; assert len(tail_rows) == r
    bycol = defaultdict(list)
    for (i, j) in cells:
        if i in tail_rows: bycol[j].append(i)
    tail_bound = 0
    for j, rs in bycol.items():
        assert len(rs) <= 2 and (len(rs) == 1 or abs(rs[0] - rs[1]) == 1); tail_bound += 1
    assert tail_bound == r, (V, tail_bound, r)      # r=1: one cell; r=2: three cells in two columns
    total += tail_bound
    assert sum(len(v) for v in [cells]) == (V - 3) * (V - 4) // 2
    return total, detail
bad = 0
for V in range(7, 401):
    u, det = U_from_cells(V)
    if u != U_formula(V): bad += 1; print('MISMATCH', V, u, U_formula(V))
print('V = 7..400: block sum == floor((V-4)(V+1)/6) for all V:', bad == 0)
table = {9: 8, 11: 14, 13: 21, 15: 29, 17: 39, 21: 62, 31: 144, 101: 1649}
print('draft table U(V):', all(U_formula(V) == u for V, u in table.items()), {V: U_formula(V) for V in table})
print('CLAIMS U(9..21 odd):', [U_formula(V) for V in range(9, 22, 2)], ' U(31), U(101):', U_formula(31), U_formula(101))
print('Theorem C value (V-1)(V-3)/8 at odd V:', {V: (V - 1) * (V - 3) // 8 for V in table})
print('Theorem M (3V^2-11V)/16:', {V: (3 * V * V - 11 * V) / 16 for V in table})
print('U(V) <= Theorem M integer bound ceil(M)-1 ?', {V: U_formula(V) <= -(-(3 * V * V - 11 * V) // 16) - 1 for V in table})
print('U(V) < (V-1)(V-3)/8 anywhere in 7..400?', any(U_formula(V) < ((V - 3) // 2) * ((V - 3) // 2 + 1) // 2 for V in range(7, 401)))
print('blocks for V=13:', U_from_cells(13))
