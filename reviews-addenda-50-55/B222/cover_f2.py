# every star (up to symmetry) of degree k with F<3/25: contains one of the 137 patterns (own matcher) or has no allowed choice of signs (node table, own tree search)?
import sys,time
from trees import *
import match
from match import Star,border,occurs
from pats import read
from node_t import signs_ok
WT.update(mark=0,u=32,a1=0,a2=25,M=19,Xb=-21,h=2,b2=16,bs=3,bi=23)
P=read('/home/claude/gap1/B222/w220/p2.pat'); fs=frozenset
def star(k,W4,Fp,Fq):
    qs={fs(x) for t in Fq for x in ((t[0],t[1]),(t[1],t[2]),(t[0],t[2]))}
    W=[]
    for t in W4:
        a,b,c,d=t; W.append(t if fs((a,c)) in qs else (b,c,d,a))
    return Star(W,list(range(k)))
if __name__=='__main__':
    from collections import Counter
    for k,S in level(int(sys.argv[1])):
        if k<int(sys.argv[2]): continue
        C=Counter(); t0=time.time(); hit=Counter()
        for st in S:
            A=sorted(decor(k,st[1]),key=lambda x:x[0]);B=sorted(decor(k,st[2]),key=lambda x:x[0])
            if not A or not B or A[0][0]+B[0][0]>=101: continue
            R=star(k,st[3],st[1],st[2]); assert {f for f,e in R.B.items() if e==0}==set(map(fs,st[1]))
            for a,x in A:
                for b,y in B:
                    if a+b>=101: break
                    R.neg={};R.surf=set()
                    for t,kd,bit,_ in x+y:
                        f=fs(t); s=[fs((t[0],t[1])),fs((t[1],t[2])),fs((t[0],t[2]))]
                        R.neg[f]=set() if kd=='5' else set(s) if kd=='X' else {z for z in s if kd in z}
                        if bit: R.surf.add(f)
                    h=next((p['id'] for p in P if occurs(p,R)),None)
                    if h is not None: C['pattern']+=1; hit[h]+=1
                    elif not signs_ok(R): C['signs of one tetrahedron']+=1
                    else: C['SURVIVES']+=1; print('SURVIVES',k,a+b-100,st,x,y)
        print('k',k,dict(C),'patterns used',len(hit),'%.0fs'%(time.time()-t0),flush=True)
