# test on real objects: P822 points, 6x8 grids, 47-grid. EXACT determinants. 14 rules of P926 on every triple of shapes P, Q; forced small patterns; look-alike windows
import json,itertools as I,sys,collections
from lib import det
lib=json.load(open('../grid2/prover-ramsey/library.json'));SH={'path':[(0,1,2),(0,3,4),(1,5,6)],'one':[(0,1,2),(0,3,4),(5,6,7)]}
def run(fn):
    s=json.load(open(fn));R=s['rays4'];M=[tuple(sorted(t)) for t in s['members']];n=len(R);memo={}
    def sg(*q):
        t=tuple(sorted(q));k=memo.get(t)
        if k is None:
            d=det([R[i] for i in t]);k=memo[t]=(d>0)-(d<0)
        inv=sum(q[i]>q[j] for i in range(4) for j in range(i+1,4));return -k if inv%2 else k
    pr={}
    for t in M:
        for a,b in I.permutations(t,2):pr[a,b]=(t,next(x for x in t if x not in(a,b)))
    at=collections.defaultdict(list)
    for t in M:
        for p in t:at[p].append(t)
    # rules
    fire=set();tot=0
    for T in M:
        for x,y,z in I.permutations(T):
            for T2 in at[x]:
                if T2==T:continue
                u=[p for p in T2 if p!=x]
                for T3 in at[y]:           # shape P
                    if T3==T or set(T3)&set(T2):continue
                    v=[p for p in T3 if p!=y];tot+=1
                    for uu in I.permutations(u):
                        for vv in I.permutations(v):
                            P=(x,y,z)+uu+vv
                            for ru in lib['path']:
                                w={sg(*[P[i] for i in f])*(1 if b else -1) for f,b in ru}
                                if w=={1} or w=={-1}:fire.add(frozenset((T,T2,T3)))
    for T,T2 in I.combinations(M,2):
        c=set(T)&set(T2)
        if len(c)!=1:continue
        x,=c
        for T3 in M:
            if set(T3)&(set(T)|set(T2)):continue
            tot+=1
            for A,B in((T,T2),(T2,T)):
                for a in I.permutations([p for p in A if p!=x]):
                    for b in I.permutations([p for p in B if p!=x]):
                        for r in I.permutations(T3):
                            P=(x,)+a+b+r
                            for ru in lib['one']:
                                w=None
                                for f,g in ru:
                                    k=sg(*[P[i] for i in f])*(1 if g else -1)
                                    if w is None:w=k
                                    if k!=w or k==0:break
                                else:fire.add(frozenset((T,T2,T3)))
    # small forced patterns
    tri=set()
    for a,b,c in I.combinations(range(n),3):
        if (a,b) in pr and (b,c) in pr and (a,c) in pr:
            S={pr[a,b][0],pr[b,c][0],pr[a,c][0]}
            if len(S)==3:tri.add(frozenset(S))
    win=set();pas=set()
    for S in I.combinations(M,2):
        c=set(S[0])&set(S[1])
        if len(c)==1:
            a=[p for p in S[0] if p not in c];b=[p for p in S[1] if p not in c]
            for b2 in I.permutations(b):
                if (a[0],b2[0]) in pr and (a[1],b2[1]) in pr:
                    U=frozenset((S[0],S[1],pr[a[0],b2[0]][0],pr[a[1],b2[1]][0]))
                    if len(U)==4:(pas if len({p for t in U for p in t})==6 else win).add(U)
    wic=0;wf=0
    for S,T in I.combinations(M,2):
        if set(S)&set(T):continue
        for q in I.permutations(T):
            if all((x,y) in pr for x,y in zip(S,q)):
                U={pr[x,y][0] for x,y in zip(S,q)}
                if len(U)==3:
                    wic+=1;wf+=any(frozenset(z) in fire for z in I.combinations([S,T]+list(U),3))
    f=lambda C:sum(any(frozenset(z) in fire for z in I.combinations(U,3)) for U in C)
    print(s.get('name',fn)[:50],'| members',len(M),'points',n,'| triples of shapes P,Q',tot,'rules fire on',len(fire),'| triangles (6,3)',len(tri),'with a fired triple',f(tri),'| windows',len(win),f(win),'| Pasch',len(pas),f(pas),'| wickets',wic,wf,flush=True)
A='../atlas/shapes/'
for fn in sys.argv[1:]:run(A+fn)
