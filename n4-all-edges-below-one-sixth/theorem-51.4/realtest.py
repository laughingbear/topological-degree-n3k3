# checks the clauses of sat.py on real shapes (whole numbers): geometry for named corners and for every unnamed corner as r; sign rules against a direct computation
import numpy as np, random, itertools, sys, math
from itertools import combinations
import sat
from sat import Pattern, Model, psign
from fractions import Fraction
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def det(M):
    M=[list(map(int,r)) for r in M]; n=len(M); s=1; prev=1
    for i in range(n-1):
        if M[i][i]==0:
            for j in range(i+1,n):
                if M[j][i]: M[i],M[j]=M[j],M[i]; s=-s; break
            else: return 0
        for j in range(i+1,n):
            for k in range(i+1,n): M[j][k]=(M[j][k]*M[i][i]-M[j][i]*M[i][k])//prev
        prev=M[i][i]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
def chis(X): return {f:sg(det([[1]+X[i] for i in f])) for f in combinations(range(len(X)),5)}
def neigh(ch,V):
    for S in combinations(range(V),6):
        l=[(-1)**i*ch[S[:i]+S[i+1:]] for i in range(6)]
        if 0 in l or sum(l)!=0: return False
    return True
def shape(V,steps):
    while True:
        X=[[round(1000*f(m*2*math.pi*(i+.2*random.random())/V)) for m in(1,2) for f in(math.cos,math.sin)] for i in range(V)]
        ch=chis(X)
        if neigh(ch,V): break

    acc=0
    for _ in range(steps):
        i=random.randrange(V); r=random.choice([100,300,800]); Y=[x[:] for x in X]
        Y[i]=[x+random.randint(-r,r) for x in Y[i]]
        c2=chis(Y)
        if neigh(c2,V): X,ch=Y,c2; acc+=1
    return X,ch,acc
tot=dict(shapes=0,stars=0,geo=0,rgeo=0,rules=0,broken=0,learn=0,objs=0)
for sh in range(int(sys.argv[2]) if len(sys.argv)>2 else 12):
    V=random.choice([8,9,10,11]); X,ch,acc=shape(V,60)
    C=[[random.randint(-99,99) for _ in range(4)] for _ in range(V)]
    chi=lambda *t: psign(t)*ch[tuple(sorted(t))]
    side={T:{x:chi(*T,x) for x in range(V) if x not in T} for T in combinations(range(V),4)}
    surf={T for T,d in side.items() if len(set(d.values()))==1}
    tot['shapes']+=1
    for p,q in random.sample(list(itertools.permutations(range(V),2)),12):
        nb={}
        for T in surf:
            if p in T and q in T:
                a,b=[x for x in T if x not in(p,q)]; nb.setdefault(a,[]).append(b); nb.setdefault(b,[]).append(a)
        if len(nb)<5: continue
        ring=[min(nb)]; ring.append(nb[ring[0]][0])
        while len(ring)<len(nb): ring.append([x for x in nb[ring[-1]] if x!=ring[-2]][0])
        if chi(p,q,*ring[:3])<0: ring.reverse()
        k=len(ring); tot['stars']+=1
        def beyond(T):      # the smaller side seen from the bulk is not known: return both sides
            d=side[tuple(sorted(T))]; return [frozenset(x for x in d if d[x]==s) for s in(1,-1)]
        objs=[];tets=[]
        for t in combinations(range(k),3):
            c=[ring[i] for i in t]
            for s,(v,u) in (('p',(p,q)),('q',(q,p))):
                if frozenset([v]) in beyond([u]+c):
                    objs.append(('T',s,t,'*'))
                    if tuple(sorted([v]+c)) in surf:
                        objs.append(('H',s,t)); tot['objs']+=1
                        for m in range(3):
                            a,b,d=t[m],t[(m+1)%3],t[(m+2)%3]
                            if (a-b)%k in(1,k-1) and (a-d)%k in(1,k-1): objs.append(('M',s,(a,b,d)))
        for t in combinations(range(k),4):
            if frozenset([p,q]) in beyond([ring[i] for i in t]): tets.append(t)
        assert len(tets)==k-3 and len([o for o in objs if o[0]=='T'])==2*(k-2)
        for t in tets: # ac in the q-fan, bd in the p-fan, up to rotation: convention of the text format
            pass
        for e in range(k): objs.append(('S',(e,(e+1)%k)))
        # random part of the star
        nc=random.randint(4,min(k,7)); sub=sorted(random.sample(range(k),nc)); mp={c:i for i,c in enumerate(sub)}
        ob=[(o[0],tuple(mp[x] for x in o[1])) if o[0]=='S' else (o[0],o[1],tuple(mp[x] for x in o[2]))+tuple(o[3:]) for o in objs if all(x in mp for x in (o[1] if o[0]=='S' else o[2]))]
        tt=[tuple(mp[x] for x in t) for t in tets if all(x in mp for x in t)]
        un=[x for x in range(V) if x not in(p,q) and x not in [ring[c] for c in sub]]
        par=bool(un) and random.random()<.5
        g=random.choice(un) if par else None
        M=Model(Pattern(0,nc,tt,ob),par,True)
        real={0:p,1:q}; real.update({i+2:ring[c] for i,c in enumerate(sub)})
        if par: real[M.g]=g
        inv={v:key for key,v in M.L.V.d.items()}
        def truth(l,rr):
            key=inv[abs(l)] if abs(l) in inv else inv.setdefault(abs(l),[k0 for k0,v in M.L.V.d.items() if v==abs(l)][0])
            if key[0]=='c': v=chi(*[rr[x] for x in key[1]])>0
            elif key[0]=='s': v=det([C[rr[x]] for x in key[1]])>0
            else:
                T=[rr[x] for x in key[1]]; nm={rr[x] for x in M.named}
                v=not any(chi(*T,y)==key[2] for y in range(V) if y not in T and y not in nm)
            return v==(l>0)
        for c in M.geom(M.named+([M.g] if par else [])): tot['geo']+=1; assert any(truth(l,real) for l in c),('geo',c)
        for r in un:
            rr=dict(real); rr[M.nr]=r
            for c in M.rclauses: tot['rgeo']+=1; assert any(truth(l,rr) for l in c),('r',c)
        # learned facts: second model with the real positions
        from pysat.solvers import Solver
        R=Solver(name='glucose4',bootstrap_with=M.rclauses)
        A=[]
        for f in combinations(M.named,5):
            l=M.L.chi(*f); A.append(l if truth(l,real) else -l)
        for T in combinations(M.named,4):
            for s in (1,-1):
                N=M.L.N(T,s); inv[N]=('N',T,s); tr=truth(N,real)
                if not R.solve(assumptions=A+[s*M.L.chi(*T,M.nr)]): tot['learn']+=1; assert tr,('learned',T,s)
                # direct computation of the rules
                RT=[real[x] for x in T]; B=[x for x in M.named if x not in T and chi(*RT,real[x])==s]
                bad=False
                if tr:
                    hasend=0 in T or 1 in T or 0 in B or 1 in B
                    def mus(v):
                        five=RT+[v]; # relation sum l_i C_i=0, l_i>0 <=> facet i (oriented outward) positive
                        l=[(-1)**i*det([C[y] for y in five[:i]+five[i+1:]]) for i in range(5)]
                        return [sg(x)*chi(*five) for x in l]
                    # orientation of the convention: facet positive iff det sign = side it is empty on
                    m0=sg(det([C[y] for y in RT]))
                    if hasend:
                        if not B and not(0 in T and 1 in T and T not in M.free4): bad|= m0!=s
                        for v in B:
                            m=mus(real[v]); 
                            # check normalisation: mu_v = -s(T)*side
                            assert m[4]*(-m0*s) in (1,-1)
                            fl=m[4]*(-m0*s); m=[fl*x for x in m]
                            if math.prod(m)<0: bad=True
                            if len(B)==1 and not(m.count(1)==5 or (m.count(1)==1 and m[4]==-1)): bad=True
                        if par and chi(*RT,g)==-s and not(not B and 0 in T and 1 in T and T not in M.free4):
                            # coefficients of C_g in the basis T
                            D=det([C[y] for y in RT]); neg=0
                            for i in range(4):
                                t=[C[y] for y in RT]; t[i]=C[g]; neg+= (det(t)<0)!=(D<0)
                            bad|= (m0==s)!=(neg%2==0)
                cl=M.rules(T,s)
                br=any(not any(truth(l,real) for l in c) for c in cl)
                tot['rules']+=1; tot['broken']+=br
                assert br==bad,('rule',T,s,br,bad,B)
        R.delete()
print(tot,'no failure')
