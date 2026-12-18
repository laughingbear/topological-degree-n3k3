import sys, hashlib
from twopoly_sat import Enc
L, Lp, K = map(int, sys.argv[1:4])
e = Enc(L, Lp); cls = e.build(K)
s = "p cnf %d %d\n" % (e.pool.top, len(cls)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cls)
fn = f"twopoly_{L}_{Lp}_K{K}.cnf"; open(fn, "w").write(s)
print(fn, e.pool.top, len(cls), hashlib.sha256(s.encode()).hexdigest())
