"""Exploration: which P-part slots are needed for SA's last 1/2?  For each subset of the 8 (fan, edge) slot positions of the
P-part (all 4 states kept together), compare max(z-part + subset) with max(z-part) + max(subset)."""
import itertools
from gadgets import gadget_SA, max_milp, win, single_row_terms, pair_row_terms
V=21; z=0; P=(9,10)
WP=win(P,V); Wz=win((z,),V)
positions=[(u,j) for u in P for j in [(z-2)%V,(z-1)%V,z,(z+1)%V]]
def states(sub):
    out=[]
    for zfirst in (True,False):
        Nz=() if zfirst else tuple(sorted(P)); NP=(z,) if zfirst else ()
        for first in (0,1):
            s,p=single_row_terms(z,WP,Nz,V)
            pr=[t for t in pair_row_terms(P,Wz,NP,first,V) if (t[0],t[1]) in sub]
            out.append((s+pr,p))
    return out
def statesP(sub):
    out=[]
    for zfirst in (True,False):
        NP=(z,) if zfirst else ()
        for first in (0,1):
            out.append(([t for t in pair_row_terms(P,Wz,NP,first,V) if (t[0],t[1]) in sub],[]))
    return out
mz=max_milp(gadget_SA(V,z,P,('z',)),V)
res=[]
for r in range(1,9):
    for sub in itertools.combinations(positions,r):
        sub=set(sub); joint=max_milp(states(sub),V); mp=max_milp(statesP(sub),V)
        if joint<mz+mp: res.append((r,sorted(sub),joint,mz,mp))
    if res: break
print('smallest P-slot subsets whose joint max with the z-part is below the sum of separate maxima:')
for x in res: print(x)

# decomposition test: z-part + middle slots (edges (z-1,z),(z,z+1)) of BOTH fans; and outer slots alone
mid={(u,j) for u in P for j in ((z-1)%V,z)}; outer={(u,j) for u in P for j in ((z-2)%V,(z+1)%V)}
Mm=max_milp(states(mid),V); Mo=max_milp(statesP(outer),V); Mmid_alone=max_milp(statesP(mid),V)
print(f'z-part + middle slots of both fans: max {Mm} (z alone {mz}, middle alone {Mmid_alone}); outer slots alone: max {Mo};  sum {Mm+Mo} vs SA = 36')
from gadgets import flatten
print('brackets involved in (z-part + middle slots):', len(flatten(states(mid),V)[0]))

# brute force of statement (i) on its 22 brackets (independent of the MILP)
from gadgets import eval_all
sets, tot = eval_all(states(mid), V)
print(f'brute force over all 2^{len(sets)} patterns: max of (z-part + 4 middle slots) = {tot.max()} units (claim 20); number of maximisers {(tot==tot.max()).sum()}')
