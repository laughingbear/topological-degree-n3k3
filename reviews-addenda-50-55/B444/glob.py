import sys, time, json, itertools as it
from r2 import *
U=[(0,0),(0,1),(1,0),(1,1)]
NP=[('a',e,f) for e in(-1,0,1) for f in(-1,0,1)]+[('b',)+u for u in U]+[('c',)+u for u in U]
IX={p:i for i,p in enumerate(NP)}
F4={s:i+1 for i,s in enumerate(it.combinations(range(17),4))}
def L(*s): return par(s)*F4[tuple(sorted(s))]
def ev(w,t):   # value of a 2-letter word at L=t  (letters are pairs (x,y)); w entries 'L' or (x,y)
    return w
def windows():
    """from the words: W(V), V=(v1,v2). A window's 7 points in fixed order, read off from integer steps d1,d2."""
    d1,d2=1,3   # any steps with nine different e1*d1+e2*d2
    nameA={e*d1+f*d2:('a',e,f) for e in(-1,0,1) for f in(-1,0,1)}; nameB={x*d1+y*d2:('b',x,y) for x,y in U}; nameC={x*d1+y*d2:('c',x,y) for x,y in U}
    assert len(nameA)==9 and len(nameB)==4 and len(nameC)==4
    out={}
    for v1 in ['L']+U:
        for v2 in ['L']+U:
            if v1!='L' and v2!='L': continue
            def cell(let):
                a=let if v1=='L' else v1; b=let if v2=='L' else v2
                return a[0]*d1+b[0]*d2, a[1]*d1+b[1]*d2
            j0,k0=cell((0,0)); j1,k1=cell((1,1)); d=j1-j0; assert d==k1-k0>0
            for let in U: assert cell(let)==(j0+let[0]*d,k0+let[1]*d)
            i0=j0-k0
            out[(v1,v2)]=[IX[nameA[i0-d]],IX[nameA[i0]],IX[nameA[i0+d]],IX[nameB[j0]],IX[nameB[j1]],IX[nameC[k0]],IX[nameC[k1]]]
    return out
MEM=[(IX[('a',u[0]-v[0],u[1]-v[1])],IX[('b',)+u],IX[('c',)+v]) for u in U for v in U]
def raw():
    G=[];Fc=[];C=[]
    for p,q in it.combinations(range(17),2):
        for r,s,t,u in it.combinations([i for i in range(17) if i not in(p,q)],4):
            gp([(L(p,q,r,s),L(p,q,t,u)),(-L(p,q,r,t),L(p,q,s,u)),(L(p,q,r,u),L(p,q,s,t))],G)
    def nodep(vs,first,second):  # v's: 5 points; relation sum (-1)^i det(omit i) v_i ; forbid first +, second -, and reverse
        co=[(1 if i%2==0 else -1)*L(*(vs[:i]+vs[i+1:])) for i in range(5)]
        pat=[co[vs.index(x)] for x in first]+[-co[vs.index(x)] for x in second]
        Fc.append([-x for x in pat]); Fc.append(pat)
    for s,t in it.combinations(MEM,2):
        sh=set(s)&set(t); assert len(sh)<=1
        if sh:
            a=[x for x in s if x not in sh]; b=[x for x in t if x not in sh]; nodep(list(sh)+a+b,a,b)
        else:
            for om in s+t:
                a=[x for x in s if x!=om]; b=[x for x in t if x!=om]; nodep(a+b,a,b)
    R=table(); trip=[0,0]
    for T in it.permutations(MEM,3):
        n=[len(set(T[0])&set(T[1])),len(set(T[0])&set(T[2])),len(set(T[1])&set(T[2]))]; labs=[]
        S=[set(t) for t in T]
        if n==[1,1,0] and not(S[0]&S[1]&S[2]) :
            x,=S[0]&S[1]; y,=S[0]&S[2]; z,=S[0]-{x,y}
            labs=[('P',dict(zip(RP,(x,y,z)+a+b))) for a in it.permutations(S[1]-{x}) for b in it.permutations(S[2]-{y})]; trip[0]+=1
        elif n==[1,0,0]:
            x,=S[0]&S[1]
            labs=[('Q',dict(zip(RQ,(x,)+a+b+c))) for a in it.permutations(S[0]-{x}) for b in it.permutations(S[1]-{x}) for c in it.permutations(S[2])]; trip[1]+=1
        for sh,l in labs:
            for nm,p,q in R:
                if nm[0]!=sh: continue
                w=[L(*[l[a] for a in f]) for f in p]+[-L(*[l[a] for a in f]) for f in q]
                C.append(tuple(sorted(-x for x in w))); C.append(tuple(sorted(w)))
    return G,Fc,[list(c) for c in set(C)],trip
def glue(ws):
    par_=list(range(2381)); sgn=[1]*2381
    def find(v):
        s=1
        while par_[v]!=v: s*=sgn[v]; v=par_[v]
        return v,s
    ref=ws[0] if ws else None; conf=0
    for w in ws[1:]:
        for pl in it.combinations(range(7),4):
            a=L(*[ref[i] for i in pl]); b=L(*[w[i] for i in pl])
            (ra,sa),(rb,sb)=find(abs(a)),find(abs(b)); s=(1 if a>0 else -1)*(1 if b>0 else -1)*sa*sb
            if ra==rb: conf+=(s==-1)
            else: par_[rb]=ra; sgn[rb]=s
    m=[0]*2381
    for v in range(1,2381): r,s=find(v); m[v]=r*s
    return m,len({abs(x) for x in m[1:]}),conf
def apply(cl,m):
    out=set()
    for c in cl:
        d={m[x] if x>0 else -m[-x] for x in c}
        if not any(-x in d for x in d): out.add(tuple(sorted(d)))
    return out
if __name__=="__main__":
    t0=time.time(); G,Fc,C,trip=raw(); print("raw clauses G,F,C",len(G),len(Fc),len(C),"ordered triples P,Q",trip,round(time.time()-t0),"s",flush=True)
    W=windows()
    for k,w in W.items(): print(k,[NP[i] for i in w])
    keys=list(W); d1=[k for k in keys if k[0]=='L' and k[1]!='L']; d2=[k for k in keys if k[1]=='L' and k[0]!='L']
    import pickle; pickle.dump((G,Fc,C),open("raw.pkl","wb"))
    for name,ks,useC,useF in [("nine",keys,1,1),("eight",d1+d2,1,1),("nine no circle rules",keys,0,1),("eight no circle rules",d1+d2,0,1),("no gluing",[],1,1),("d1 only",d1,1,1),("d2 only",d2,1,1)]:
        m,nc,conf=glue([W[k] for k in ks]); g=apply(G,m); f=apply(Fc,m) if useF else set(); c=apply(C,m) if useC else set()
        t=time.time()
        with Solver(name="cadical153",bootstrap_with=list(g|f|c)) as S: r=S.solve()
        print(name,"classes",nc,"self-negative",conf,"clauses",len(g),len(f),len(c),"SAT" if r else "UNSAT",round(time.time()-t),"s",flush=True)
