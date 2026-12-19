from lp71 import *
names, rows = build([twoxa, x2Cb(3)], False)
n = len(names)
A = np.array([[float(d.get(k, 0)) for k in names] for d, r in rows]); bb = np.array([float(r) for d, r in rows])
c = np.zeros(n); c[0] = -1
res = linprog(c, A_ub=A, b_ub=bb, bounds=[(None, None)]*n, method='highs'); y = -res.ineqlin.marginals
S = [i for i in range(len(rows)) if y[i] > 1e-9]
M = [[F(rows[i][0].get(k, 0)) for i in S] + [F(1 if k == 'x' else 0)] for k in names]
ys = rref_solve(M, len(S))
for t, i in enumerate(S): print(ys[t], rows[i])
# exact check: sum y_r A_r == e_x
tot = {k: sum(ys[t]*F(rows[S[t]][0].get(k, 0)) for t in range(len(S))) for k in names}
print('combination =', {k: v for k, v in tot.items() if v != 0}, ' bound =', sum(ys[t]*rows[S[t]][1] for t in range(len(S))))
