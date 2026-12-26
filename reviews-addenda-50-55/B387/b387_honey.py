# B387: the honeycomb walk built from the TEXT of step5/cp-break/REPORT.md (Task 1, rule (A)), compared with the
# three-row rule under X_a = L_a, Y_b = R_(A+6-b).  Also: my configurations against the author's json files.
import sys, json, os
from fractions import Fraction as F
import b387_rules as B

def walk(A, R):
    """central triangles (a,b,c), a+b+c in {s, s+1}, s = A+C+2; rows c = 1, 3, 5, ..; forward rows a = 1..A, backward rows a = A..1;
       between rows: +c, -b, +c.  In a row the steps alternate +-a and -+b; the step that keeps the sum in {s, s+1} is taken."""
    C = 2 * R - 1; Bn = A + C; s = A + C + 2
    a, c = 1, 1; b = s - a - c
    W = [(a, b, c)]
    def step(da, db, dc):
        nonlocal a, b, c
        a += da; b += db; c += dc
        assert 1 <= a <= A and 1 <= b <= Bn and 1 <= c <= C and a + b + c in (s, s + 1), (a, b, c)
        W.append((a, b, c))
    row = 0
    while True:
        fwd = (row % 2 == 0)
        target = A if fwd else 1
        while True:
            sm = a + b + c
            if fwd:
                if sm == s:
                    if a == target: break
                    step(1, 0, 0)
                else: step(0, -1, 0)
            else:
                if sm == s + 1: step(-1, 0, 0)
                else:
                    if a == target: break
                    step(0, 1, 0)
        if c == C: break
        step(0, 0, 1); step(0, -1, 0); step(0, 0, 1)
        row += 1
    return W, [t for t in W if sum(t) == s], Bn, C

if __name__ == '__main__':
    for A in (2, 3, 4, 5, 6, 8, 12, 16, 24, 32):
        W, mem, Bn, C = walk(A, 3)
        P, cyc, M, _, _ = B.three(A)
        mine = [(t[0][1], A + 6 - t[1][1], t[2][1]) for t, _ in M]
        print(f"A={A:2d}: walk length {len(W)}, members with a+b+c=s: {len(mem)} (formula A*R+ceil(R/2)-1 = {3*A+1}), "
              f"all walk triples distinct: {len(set(W)) == len(W)}, three-row members == honeycomb members in walk order: {mine == mem}")
    # formula of the member count for other R (sanity of my reading of the walk)
    ok = all(len(walk(A, R)[1]) == A * R + (R + 1) // 2 - 1 for A in range(2, 12) for R in range(1, 9))
    print('member count A*R + ceil(R/2) - 1 for 2<=A<=11, 1<=R<=8:', ok)
    # author's files against my build
    d = '/home/claude/blitz-D-2026-12-26/step5/cp-bottom-build/'
    fr = lambda v: F(int(v[0]), int(v[1]))
    for name, build in (('bottom', B.bottom), ('three', B.three), ('four', B.four)):
        res = []
        for fn in sorted(os.listdir(d)):
            if fn.startswith(name + '_') and fn.endswith('.json'):
                A = int(fn[len(name) + 1:-5]); J = json.load(open(d + fn))
                P, cyc, M, _, _ = build(A)
                same = (len(J['z']) == len(cyc)
                        and all((fr(z[0]), fr(z[1])) == P[k][:2] for z, k in zip(J['z'], cyc))
                        and all(fr(v) == P[k][2] for v, k in zip(J['s'], cyc))
                        and all(fr(v) == P[k][3] for v, k in zip(J['d'], cyc))
                        and [sorted(m) for m in J['members']] == [sorted(cyc.index(k) for k in t) for t, _ in M]
                        and [fr(v) for v in J['times']] == [t for _, t in M])
                res.append((A, same))
        print(name, 'author json == my build from the text (corners, order, s, d, members, order of members, times):', sorted(res))
