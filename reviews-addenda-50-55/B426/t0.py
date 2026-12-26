import random, sys
sys.argv=['x','0']
exec(open('tC.py').read().split("from collections import Counter")[0])
def cutok(T,W):
    S=faces(T); W=set(W); E=[s for s in S if len(s)==2 and len(W&set(s))==1]
    Tr=[s for s in S if len(s)==3 and 0<len(W&set(s))<3]; Te=[t for t in T if 0<len(W&set(t))<4]
    adj={e:set() for e in E}
    for t in Tr:
        x,y=[e for e in combinations(t,2) if e in adj]; assert y not in adj[x]; adj[x].add(y); adj[y].add(x)
    def conn(rm):
        L=[e for e in E if e not in rm]; seen={L[0]}; st=[L[0]]
        while st:
            for y in adj[st.pop()]:
                if y not in seen and y not in rm: seen.add(y); st.append(y)
        return len(seen)==len(L)
    c3=conn(()) and all(conn(z) for z in combinations(E,2))
    return len(E)-len(Tr)+len(Te)==2 and c3
random.seed(3); n=0;bad=0;ng=0;ngok=0
for it in range(60):
    V=random.choice([6,7,8]); F_=hull([[random.randint(-60,60) for _ in range(4)] for _ in range(V)])
    if not F_ : continue
    T=flips(set(F_),V,random.randint(0,6)); X=sorted({i for t in T for i in t}); V=len(X); S=faces(T)
    for z in range(1,2**(V-1)):
        W=[X[i] for i in range(V) if z>>i&1]; R=[x for x in X if x not in W]
        g1,g2=contr(ind(S,W)),contr(ind(S,R)); assert g1==g2
        if g1: n+=1; bad+=not cutok(T,W)
        else: ng+=1; ngok+=cutok(T,W)
print('Lemma 0: good splits',n,'failures',bad,'; not good splits',ng,'of which sphere+3-conn',ngok)
