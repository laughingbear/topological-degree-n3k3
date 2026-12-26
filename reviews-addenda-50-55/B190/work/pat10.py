import om, time, sys
from itertools import permutations
a0, a1, a2, a3, b0, b1, b2, b3, w, wp = range(10)
PAT = [((a0, b2), (a1, b3, w)), ((a1, b1), (a2, b2, w)), ((a2, b0), (a3, b1, w)), ((a2, b3), (a1, b2, wp)), ((a3, b2), (a2, b1, wp))]
if __name__ == '__main__':
    for solver in ('cadical153', 'glucose4', 'minisat22', 'lingeling'):
        M = om.OM(10)
        for (e, L) in PAT: M.deg3(e[0], e[1], list(L))
        t = time.time(); r, _ = M.solve(solver); print('pattern, all 5 edges,', solver, 'SAT' if r else 'UNSAT', round(time.time()-t, 2))
    # which sub-patterns of 4 edges are already impossible?
    from itertools import combinations
    for k in (3, 4):
        for sub in combinations(range(5), k):
            M = om.OM(10)
            for i in sub: M.deg3(PAT[i][0][0], PAT[i][0][1], list(PAT[i][1]))
            print('edges', [i for i in sub], 'SAT' if M.solve()[0] else 'UNSAT')
