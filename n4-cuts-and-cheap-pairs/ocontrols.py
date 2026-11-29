import numpy as np, otest
from lab import cyclic
from order import deg_poly, order
rng=np.random.default_rng(5); ok=True
def check(name,got,want):
    global ok; ok&=(got==want); print(("PASS " if got==want else "FAIL ")+name, got, flush=True)
# 1. no cut condition: known maxima
check("V=9 no cut d=6",otest.run(9,6,None)[0],'sat'); check("V=9 no cut d=7",otest.run(9,7,None)[0],'unsat')
check("V=10 no cut d=6",otest.run(10,6,None)[0],'sat'); check("V=10 no cut d=7",otest.run(10,7,None)[0],'unsat')
# 2. cut clauses against real maps (chirotope fixed by assumptions): cap = true number of cuts -> sat, cap-2 -> unsat; degree read back
maps=[("cyclic9",cyclic(9)),("cyclic11",cyclic(11))]+[(f"random V={V} #{i}",rng.normal(size=(V,4))) for V in (8,9,10) for i in range(3)]
for name,C in maps:
    V=len(C); o=order(C); d=deg_poly(C)[0]
    if otest.run(V,d,None,assume=otest.real_assume(C))[0]!='sat' or (otest.run(V,d+1,None,assume=otest.real_assume(C))[0]!='unsat'):
        C=C*np.array([1,1,1,-1]); d=-d      # other orientation convention: reflect
    check(f"{name}: degree {d} read back",(otest.run(V,d,None,assume=otest.real_assume(C))[0],otest.run(V,d+1,None,assume=otest.real_assume(C))[0]),('sat','unsat'))
    check(f"{name}: cuts {o}",(otest.run(V,None,o,assume=otest.real_assume(C))[0],otest.run(V,None,o-2,assume=otest.real_assume(C))[0]),('sat','unsat'))
print("ALL CONTROLS PASS" if ok else "CONTROL FAILURE")
