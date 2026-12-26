# all labelled structures on 8 corners 0..7 in the cyclic-7 model
import pickle, time
from model import *
def all8():
    base = extensions(list(range(7)), u=7)
    out = []
    for o in all_cyclic_orders(list(range(7))):
        rel = dict(zip(range(7), o))   # relabel standard heptagon 0..6 -> order o
        for e in base:
            ee = {frozenset(rel[x] for x in K): frozenset(rel[x] for x in P) for K, P in e.items()}
            out.append(build_struct(o, ee, 7))
    return out
if __name__ == "__main__":
    t=time.time(); S8 = all8(); print(len(S8), "structures", round(time.time()-t,1),"s")
    keys=set(tuple(sorted((tuple(sorted(k)),tuple(sorted(v))) for k,v in s.sp.items())) for s in S8)
    print("distinct:", len(keys))
    pickle.dump([s.sp for s in S8], open('/tmp/r2_all8.pkl','wb'))
