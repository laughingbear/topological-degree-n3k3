# every clean star of degree k with F<3/25: possible in the full sign model (all points of the star, and G if parity)?
import sys,time
from trees import *
from mysat import M
k=int(sys.argv[1]); parity=len(sys.argv)>2 and sys.argv[2]=='par'
t0=time.time(); ring=[(i,(i+1)%k) for i in range(k)]
m=M(k,ring,ring,parity); m.start(True); print('model',m.nv,len(m.A),len(m.B),'%.0fs'%(time.time()-t0),flush=True)
def tokens(st,dp,dq):
    out=set()
    for e,D in ((0,dp),(1,dq)):
        for t,kd,b,_ in D:
            out.add(('K',e,t,kd))
            if b: out.add(('H',e,t))
    return frozenset(out|{('W',t) for t in st[3]})
def itok(x,f,sw):
    g=lambda t:tuple(sorted(f[a] for a in t))
    if x[0]=='W': return ('W',g(x[1]))
    e=x[1]^sw
    return ('H',e,g(x[2])) if x[0]=='H' else ('K',e,g(x[2]),f[x[3]] if isinstance(x[3],int) else x[3])
cores=[];n=0;ncore=0;sat=[];ctrl=0;okc=0
S=dict(level(k))[k]
for st in sorted(S,key=key):
    P=sorted(decor(k,st[1]),key=lambda x:x[0]);Q=sorted(decor(k,st[2]),key=lambda x:x[0])
    for a,dp in P:
        for b,dq in Q:
            if a+b>=2024: break
            n+=1; T=tokens(st,dp,dq)
            if any(c<=T for c in cores): continue
            r=m.solve(sorted(T,key=str),20000)
            if r is None: sat.append((a+b-2000,st,dp,dq)); print('SURVIVES F*200 =',a+b-2000,st,dp,dq,flush=True); continue
            r=m.shrink(r) if len(r)>1 else r; ncore+=1
            for f in maps(k):
                for sw in (0,1): 
                    c=frozenset(itok(x,f,sw) for x in r)
                    if c not in cores: cores.append(c)
            print('core',len(r),sorted(map(str,r)),'%.0fs'%(time.time()-t0),flush=True)
print('RESULT k',k,'parity',parity,'stars with F<3/25:',n,'own contradictions',ncore,'surviving',len(sat),'learned facts',len(m.facts),'%.0fs'%(time.time()-t0))
