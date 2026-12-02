import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# read the published pattern-only survey (n4-sparse-and-V14/logs/survey) and classify classes by block structure
import re, glob, collections
import os; S=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','n4-sparse-and-V14','logs','survey','')  # published survey logs (addendum 7)
rows=[]
for fn in glob.glob(S+'p_*_*.txt'):
    for line in open(fn):
        m=re.search(r'V=(\d+) h=(\d+) U=\(([^)]*)\): max sum = h\*b - (\S+) = (\S+)',line)
        if not m: continue
        V,h=int(m[1]),int(m[2]); U=tuple(int(x) for x in m[3].split(',') if x.strip()); mx=None if m[5]=='?' else int(m[5])
        rows.append((V,h,U,mx))
def blocks(U,V):
    Us=set(U); starts=[u for u in U if (u-1)%V not in Us]; out=[]
    for s in starts:
        L=0
        while (s+L)%V in Us: L+=1
        out.append((s,L))
    return out
def cdist(a,b,V): d=(a-b)%V; return min(d,V-d)
def dist_set(A,B,V): return min(cdist(a,b,V) for a in A for b in B)
def family(U,V):
    """one block of length >=2, all other vertices isolated singletons; returns (len, min distance singleton-block, min distance singleton-singleton)"""
    bl=blocks(U,V); big=[x for x in bl if x[1]>=2]
    if len(big)!=1: return None
    s,L=big[0]; B=[(s+i)%V for i in range(L)]; Z=[x[0] for x in bl if x[1]==1]
    dB=min((dist_set([z],B,V) for z in Z),default=99); dZ=min((cdist(a,c,V) for a in Z for c in Z if a!=c),default=99)
    return L, dB, dZ
if __name__=='__main__':
    T=collections.defaultdict(lambda:[0,0,0,[]])   # key -> [classes, law true, capped, violations]
    for V,h,U,mx in rows:
        if V%2==0: continue
        b=(V-3)//2
        if h>b+1: continue
        fam=family(U,V)
        if fam is None: continue
        L,dB,dZ=fam; key=(L, 'dB>=3' if dB>=3 else f'dB={dB}')
        f=h*b-h*(h-1)//2; t=T[key]; t[0]+=1
        if mx is None: t[2]+=1; t[1]+=1
        elif mx<=f: t[1]+=1
        else: t[3].append((V,U,mx,f))
    for k in sorted(T): c,ok,cap,viol=T[k]; print(f'block length {k[0]}, singletons {k[1]}: classes {c}, law holds for patterns {ok} (capped {cap}), fails {len(viol)}', viol[:4])
