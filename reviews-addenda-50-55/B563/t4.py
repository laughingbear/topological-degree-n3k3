# nine hubs of their own, relations on at most 2 hubs
from chk import *
import gc
for bent in(0,1):
    w='bent' if bent else 'straight';t=time.time();m=Model(9,2,bent);G=m.gp(2);nv=len(m.key)-1
    for ch in((1,),(1,-1)):
        M=[c for k in range(3) for a in range(3) for c in m.member(a,3+(k-a)%3,6+3*k+a,k,charts=ch)]
        with Solver(name='cadical153',bootstrap_with=G) as S:
            S.append_formula(M);t=time.time();r=S.solve();print(w,'9 hubs, 3 slots','charts '+str(ch),'POSSIBLE for the signs' if r else 'IMPOSSIBLE',f'[{nv} sign variables, {m.ngp} relations, {len(G)+len(M)} clauses, {time.time()-t:.0f}s]',flush=True)
    # control: only two slots of the same pattern, six members, all nine hubs present
    M=[c for k in range(2) for a in range(3) for c in m.member(a,3+(k-a)%3,6+3*k+a,k)]
    r,t,_=solve(G+M);print(w,'CONTROL 9 hubs, only the six members of slots 1 and 2:',r,t,'s',flush=True)
    del G;gc.collect()
