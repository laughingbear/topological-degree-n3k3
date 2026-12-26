# Comparison with the first author's encoding (their rules.py is imported READ ONLY from step5/six-decide; nothing written there).
import sys, json, time, itertools, random
sys.dont_write_bytecode = True
sys.path.insert(0, "/home/claude/blitz-D-2026-12-26/step5/six-decide")
import rules as FA
import z3
from lib import *
import solve as ME
chi = FA.get_chi()
print("first author's CHI (i<j):", [[chi[i][j] for j in range(5)] for i in range(5)])
# (1) the 20 types
same = 0; acc = 0
for dirs in itertools.product((1, -1), repeat=5):
    for order in itertools.permutations(range(5)):
        tau = [0]*5
        for pos, x in enumerate(order): tau[x] = pos
        vals = set(dirs[i]*dirs[j]*(1 if tau[j] > tau[i] else -1)*chi[i][j] for i in range(5) for j in range(i+1, 5))
        fa = len(vals) == 1; me = (dirs, order) in TYPESET
        same += (fa == me); acc += fa
print("(1) R5: first author's rule accepts %d of 3840 (directions, order) combinations; agreement with my table on %d of 3840" % (acc, same))
# member rule
mm = 0; tot = 0
for n in (7, 11):
    for T in itertools.combinations(range(n), 3):
        for v in range(n):
            if v in T: continue
            Q, st = FA.need_state(T, v); mine = dict(member_reqs(T, n))[Q]; tot += 1; mm += ((st == 1) != (mine == 1))
print("(1b) member rule: %d (triangle, corner) pairs compared, differences %d" % (tot, mm))
# (2) same inputs, both solvers
rng = random.Random(5); t0 = time.time(); agree = 0; tests = 0; rows = []
inputs = [("SIX11 listed order", 11, ME.SIX11), ("SIX11 without member 3", 11, [m for i, m in enumerate(ME.SIX11) if i != 2])]
perms = [(0,1,2,3,5,4), (0,1,2,4,3,5), (0,1,2,4,5,3), (0,2,1,3,4,5), (1,0,2,3,4,5), (0,1,3,2,4,5), (5,4,3,2,1,0), (0,3,1,4,2,5)]
for p in perms: inputs.append(("SIX11 time order " + "".join(str(x+1) for x in p), 11, [ME.SIX11[x] for x in p]))
for name, n, mem in inputs:
    S, D = FA.build(n, mem); S.set("timeout", 60000); a = str(S.check())
    s, _ = ME.build(n, mem, use_r5=True, r5_form="table"); s.set("timeout", 60000); b = str(s.check())
    tests += 1; agree += (a == b); print("(2) %-32s first author: %-6s mine: %-6s [%.0fs]" % (name, a, b, time.time()-t0), flush=True)
print("(2) same verdict on %d of %d inputs" % (agree, tests))
# (3) cores crosswise
Jc = json.load(open("/home/claude/blitz-D-2026-12-26/step5/six-decide/core_11_3.json")); print("first author's core file keys:", list(Jc.keys()) if isinstance(Jc, dict) else type(Jc))
