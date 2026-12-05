# t4_fixrange.py -- job 024 / verifyB plan: number of FIX slots and the full FIX feasibility scan for U = (0,1,3,4) (bundle's chaingen2 model, two solvers).
# verifyB.py scans f in -6..6 only and run.sh's preflight scans -4..3; the number of fixed-edge slots here is larger, so the scan must be widened.
import sys, os, json
sys.path.insert(0, os.path.join(sys.argv[1], 'job024')); import chaingen2 as G
for U in ((0, 1, 2), (0, 1, 2, 3), (0, 1, 3, 4)):
    for V in (21, 25):
        sh = G.Shape(V, U); ns = sum(len(sh.edge_slots(e)) for e in sh.fix_edges); r = {}
        for solver in ('cadical195', 'glucose4'):
            feas = []
            for f in range(-ns, ns + 1):
                M = G.Model(sh, (), sh.fix_edges, solver, fixmin=f, fixmax=f)
                if M.S.solve(assumptions=M.base): feas.append(f)
                M.close()
            r[solver] = feas
        print(json.dumps({'U': U, 'V': V, 'nF': len(sh.F), 'n_fix_slots': ns, 'feasible_FIX': r}))
