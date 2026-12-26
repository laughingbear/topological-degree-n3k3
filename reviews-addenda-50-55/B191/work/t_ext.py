import time
from model import *
t=time.time()
ex = extensions(list(range(7)), u=7)
print("extensions of heptagon 0..6:", len(ex), round(time.time()-t,2),"s")
# check every extension: all 7-subsets containing 7 cyclic (verify independently by brute force over orders)
def is_cyclic(S, E7):
    E7=list(E7)
    for o in all_cyclic_orders(E7):
        if all(S.split(o[:i]+o[i+1:])[0] == alt_split(o[:i]+o[i+1:]) for i in range(7)):
            return True
    return False
import itertools
bad=0
for e in ex:
    S = build_struct(list(range(7)), e, 7)
    for drop in range(8):
        E7=[x for x in range(8) if x!=drop]
        if not is_cyclic(S,E7): bad+=1
print("non-cyclic 7-sets:", bad)
# distinct 8-orders? how many come from a cyclic 8-order (alternating oriented matroid)?
cyc8=set()
for o in itertools.permutations(range(8)):
    pass
