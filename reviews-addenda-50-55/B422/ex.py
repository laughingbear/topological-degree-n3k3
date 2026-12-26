# exact neighbourly 4-polytopes (integers), full test of P765 thms
import itertools as I, random, sys, collections, time
def normal(P,T):
    a=P[T[0]]; r=[[P[t][i]-a[i] for i in range(4)] for t in T[1:]]
    def d3(c): 
        (A,B,C),(D,E,F),(G,H,K)=[[x[j] for j in c] for x in r]
        return A*(E*K-F*H)-B*(D*K-F*G)+C*(D*H-E*G)
    n=(d3((1,2,3)),-d3((0,2,3)),d3((0,1,3)),-d3((0,1,2)))
    return n,sum(n[i]*a[i] for i in range(4))
def side(h,z): return h[0][0]*z[0]+h[0][1]*z[1]+h[0][2]*z[2]+h[0][3]*z[3]-h[1]
class Deg(Exception): pass
def mk(P,T,inn):   # inn: 5 points; oriented so interior negative. centre*5
    n,c=normal(P,T); s=n[0]*inn[0]+n[1]*inn[1]+n[2]*inn[2]+n[3]*inn[3]-5*c
    if s==0: raise Deg
    return (n,c) if s<0 else (tuple(-t for t in n),-c)
def add(P,F,inn,z):
    vis=[]
    for T,h in F.items():
        s=side(h,P[z])
        if s==0: raise Deg
        if s>0: vis.append(T)
    rid=collections.Counter(R for T in vis for R in I.combinations(T,3))
    G=dict(F)
    for T in vis: del G[T]
    for R,k in rid.items():
        if k==1:
            T=tuple(sorted(R+(z,))); G[T]=mk(P,T,inn)
    return G,vis
def hull(P,ids):
    ids=list(ids); inn=tuple(sum(P[i][k] for i in ids[:5]) for k in range(4))
    F={T:mk(P,T,inn) for T in map(tuple,map(sorted,I.combinations(ids[:5],4)))}
    for z in ids[5:]: F,_=add(P,F,inn,z)
    return F
def edeg(F):
    return collections.Counter(e for T in F for e in I.combinations(T,2))
def neigh(F,n): return len(F)==n*(n-3)//2 and len(edeg(F))==n*(n-1)//2
SC=1<<400
def cyclic(ts): 
    P=[(t,t*t,t**3,t**4) for t in ts]; return [tuple(c*SC for c in p) for p in P]
def sew(P,rng):
    n=len(P); F=hull(P,range(n)); d=edeg(F)
    U=[e for e in d if d[e]==n-2]   # universal edges
    if not U: return None
    a,b=rng.choice(U); T=rng.choice([T for T in F if a in T and b in T]); c,e=[t for t in T if t not in(a,b)]
    m1=rng.randint(1,15); m=[(P[a][k]*m1+P[b][k]*(16-m1))//16 for k in range(4)]
    g=[sum(p[k] for p in P)//n for k in range(4)]; r=rng.randint(1,7)
    for eta in (3,6,10,16,24):
        for ep in (2,5,9,14,20,28,40,60):
            w=[-((P[c][k]-m[k])*r+(P[e][k]-m[k])*(8-r))+((g[k]-m[k])*8>>eta) for k in range(4)]
            z=tuple(m[k]+(w[k]>>ep) for k in range(4)); Q=P+[z]
            try: 
                H,_=add(Q,F,tuple(sum(P[i][k] for i in range(5)) for k in range(4)),n)
            except Deg: continue
            if neigh(H,n+1): return Q
    return None
def lex(P,rng,tries=60):
    n=len(P); F=hull(P,range(n)); inn=tuple(sum(P[i][k] for i in range(5)) for k in range(4))
    for _ in range(tries):
        o=rng.sample(range(n),4); s=[rng.choice((1,-1)) for _ in o]; st=rng.choice((4,8,14))
        z=tuple(P[o[0]][k]+sum(s[j]*((P[o[j]][k]-P[o[0]][k])>>(st*j)) for j in (1,2,3)) for k in range(4))
        try: H,_=add(P+[z],F,inn,n)
        except Deg: continue
        if neigh(H,n+1): return P+[z]
    return None
S=collections.Counter(); MX=collections.defaultdict(float); fail=[]
def ck(c,m):
    if not c: fail.append(m); print('FAIL',m,flush=True)
def test(P,ids,tag):
    ids=list(ids); n=len(ids); F=hull(P,ids); ck(neigh(F,n),(tag,'neigh'))
    d=edeg(F); beta=sum(v!=4 for v in d.values()); E3=sum(v==3 for v in d.values());E5=sum(v==5 for v in d.values())
    b={x:sum(d[tuple(sorted((x,y)))]!=4 for y in ids if y!=x) for x in ids}; tot=0; S['shapes']+=1
    for x in ids:
        S['corners']+=1; r=[i for i in ids if i!=x]; G=hull(P,r); d2=edeg(G); ck(neigh(G,n-1),(tag,'sub'))
        D=[T for T in G if side(G[T],P[x])>0]; c=beta-sum(v!=4 for v in d2.values()); tot+=c
        ck(set(D)==set(G)-set(F),(tag,x,'hole')); ck(len(D)==n-4,(tag,'n-4'))
        s=collections.Counter(e for T in D for e in I.combinations(T,2)); at=collections.Counter(v for T in D for v in T)
        inner={R for R,k in collections.Counter(R for T in D for R in I.combinations(T,3)).items() if k==2}
        ck(len(inner)==n-5,(tag,'tree'))
        nf=collections.Counter(sum(R in inner for R in I.combinations(T,3)) for T in D); n1=sum(at[v]==1 for v in r)
        ck(n1==nf[1]==nf[3]+2*nf[4]+2,(tag,'C2'))
        for y in r: ck(d[tuple(sorted((x,y)))]==2+at[y],(tag,'degxu'))
        for e in d2: ck(d[e]==d2[e]+(2-s[e] if s[e] else 0),(tag,'degab'))
        N={y for y in r if at[y]==2}; plus=[e for e in d2 if d[e]!=4 and d2[e]==4]
        ck(all((d[e],s[e]) in((5,1),(3,3)) for e in plus),(tag,'k'))
        k=[0,0,0]; seen=set()
        for e in plus:
            j=len(N&set(e)); k[j]+=1
            if j==2:
                S['case_iii']+=1; u,v=e; T=[T for T in D if u in T and v in T][0]; pq=tuple(t for t in T if t not in e)
                a=[t for T2 in D if u in T2 and v not in T2 for t in T2 if t not in pq+(u,)]; a2=[t for T2 in D if v in T2 and u not in T2 for t in T2 if t not in pq+(v,)]
                ring={t for T2 in F if u in T2 and v in T2 for t in T2}-{u,v}
                ck(len(a)==len(a2)==1 and ring=={x,*pq,a[0],a2[0]},(tag,'ring')); ck(pq not in seen,(tag,'pq twice')); seen.add(pq)
                ck(not N&set(pq),(tag,'pq exc'))
        B=b[x]; ck(k[0]<=3*B,(tag,'i')); ck(k[1]<=2*B+n1+nf[3]+4*nf[4]<=5*B,(tag,'ii')); ck(k[2]<=3*B,(tag,'iii')); ck(c<=12*B and B>=2,(tag,'T2'))
        if n>=8:
            for q,val in (('c/b',c/B),('i/b',k[0]/B),('ii/b',k[1]/B),('iii/b',k[2]/B)): MX[q]=max(MX[q],val)
    ck(tot<=2*beta+3*E3+5*E5<=7*beta,(tag,'T1',tot,beta))
    if n>=8: MX['sumc/beta']=max(MX['sumc/beta'],tot/beta)
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); t0=time.time(); lim=float(sys.argv[2])
    for n in range(6,21): test(cyclic(range(n)),range(n),f'cyc{n}')
    print('cyclic done',dict(S),dict(MX),flush=True)
    while time.time()-t0<lim:
        P=cyclic(sorted(rng.sample(range(-9,10),rng.choice((6,7))))); top=rng.randint(9,20); mode=rng.choice(('sew','lex','mix'))
        while len(P)<top:
            f=sew if mode=='sew' or(mode=='mix' and rng.random()<.5) else lex
            Q=f(P,rng) 
            if Q is None: Q=(lex if f is sew else sew)(P,rng); S['fallback']+=1
            if Q is None: S['stuck']+=1; break
            P=Q; S[f.__name__]+=1
        n=len(P); S[f'V{n}']+=1; test(P,range(n),(mode,n))
        for _ in range(2):
            if n>=10: test(P,rng.sample(range(n),rng.randint(8,n-1)),'sub')
    print(dict(S)); print({k:round(v,3) for k,v in MX.items()}); print('fails',len(fail))
