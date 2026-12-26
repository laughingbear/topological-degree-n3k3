# decisions with ONE hub per slot, controls, two solvers
from chk import *
P3=[(a,(k-a)%3,k) for k in range(3) for a in range(3)]
def run(txt,m,mem,maxhub=9,charts=(1,),solvers=('cadical153',),G=None):
    G=G if G is not None else m.gp(maxhub);M=[c for t in mem for c in m.member(*t,charts=charts)]
    for s in solvers:
        r,t,_=solve(G+M,s);print(f'{txt}: {r}  [{len(m.key)-1} variables, {len(G)+len(M)} clauses, {s} {t}s]',flush=True)
for bent in(0,1):
    w='bent' if bent else 'straight';m=Model(3,2,bent);G=m.gp(9)
    one=[(a,3+b,6+k,k) for a,b,k in P3]
    run(w+' 3 hubs, 3 slots',m,one,G=G,solvers=('cadical153','glucose4'))
    run(w+' 3 hubs, 3 slots, chart of each member free (+ or - on U3)',m,one,G=G,charts=(1,-1))
    for i in range(9):run(w+f' 3 hubs, member {i} left out',m,one[:i]+one[i+1:],G=G)
    run(w+' 3 hubs, only the six members of slots 1 and 2',m,one[:6],G=G)
    m=Model(3,2,bent,DIR=False);run(w+' 3 hubs, (DIR) dropped',m,one)
    m=Model(2,1,bent);run(w+' CONTROL 2 hubs, 2 slots',m,[(a,3+b,6+k,k) for a,b,k in P3[:6]])
