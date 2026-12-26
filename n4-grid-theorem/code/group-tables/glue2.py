from glue import *
Q=S13;P=sorted({p for m in Q for p in m});rg=random.Random(4);done=0
def closed(R):return all(len(set(m)&set(R))<2 for m in Q)
L=[R for R in I.combinations(P,3) if closed(R)];rg.shuffle(L);print(len(L),'closed root sets');tally={}
for t,n,sec in((3,40,20),(5,10,60)):
    ok=0
    for R in L[:n]:
        v,E,_=num(glue(Q,R,t));R5,m=realise(v,E,seed=1,sec=sec);ok+=bool(R5)
        if not R5:print('  open',t,R,m)
    print('copies',t,'points',v,'members',len(E),'convex, exact:',ok,'of',min(n,len(L)),flush=True)
