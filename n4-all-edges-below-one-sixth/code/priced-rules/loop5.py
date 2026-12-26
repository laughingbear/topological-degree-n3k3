# new priced patterns from the stars that bind the linear program
import sys,os,time,pickle,itertools,collections,math
import numpy as np
from concurrent.futures import ProcessPoolExecutor
import sat,resc,gp,brute
from lp5 import M5,W
from lp4 import dp
from shrink import sub
import random
def nbs(P):
    F=collections.defaultdict(list)
    for i,t in enumerate(P.tets):
        for f in itertools.combinations(sorted(t),3): F[f].append(i)
    nb=[[] for _ in P.tets]
    for v in F.values():
        if len(v)==2: nb[v[0]].append(v[1]); nb[v[1]].append(v[0])
    return nb
def subL(P,ns):
    """as sub, but looks only at objects near the part"""
    if not hasattr(P,'ob'):
        P.ob=collections.defaultdict(list)
        for o in P.objs: P.ob[o[1][0] if o[0]=='S' else min(o[2])].append(o)
    cs={c for i in ns for c in P.tets[i]}; Q=sat.Pattern(0,P.n,P.tets,[o for c in cs for o in P.ob[c]]); return subT(Q,ns)
def subT(P,nodes):
    T=[P.tets[i] for i in nodes]; cs=sorted({c for t in T for c in t}); mp={c:i for i,c in enumerate(cs)}
    faces={f for t in T for f in map(frozenset,itertools.combinations(t,3))}; ob=[]
    for o in P.objs:
        if o[0]=='S':
            if all(c in mp for c in o[1]) and any(set(o[1])<=set(t) for t in T): ob.append(('S',tuple(mp[c] for c in o[1])))
        elif frozenset(o[2]) in faces: ob.append((o[0],o[1],tuple(mp[c] for c in o[2]))+((o[3] if o[3][0]!='1' else '1:%d'%mp[int(o[3][2:])],) if o[0]=='T' else ()))
    return sat.Pattern(0,len(cs),[tuple(mp[c] for c in t) for t in T],ob)
def parts(P,r):
    n=len(P.tets); nb=nbs(P)
    if not hasattr(P,'st'): P.st=list(range(n)) if n<=90 else random.sample(range(n),90)
    S={frozenset([i]) for i in P.st}
    for _ in range(r-1): S={s|{j} for s in S for i in s for j in nb[i] if j not in s}
    return sorted(map(sorted,S))
from loopc import canon
FC=[(0,1,2),(2,3,0),(3,0,1),(1,2,3)];EC=[(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
PRICE=dict(resc.PR); NP=int(os.environ.get('NP','8'))
def parse(l):
    """tree line -> sat.Pattern of the whole star (objects of clean triangles only), damage list, number of triangles not clean"""
    N=[]
    for x in l.split()[1:]:
        a=list(map(int,x.split(',')));N.append((a[:4],a[4],[(a[5+2*i],a[6+2*i]) for i in range(4)],a[13]))
    nx={};pv={};r0=N[0][0]
    for i in range(4): nx[r0[i]]=r0[(i+1)%4]; pv[r0[(i+1)%4]]=r0[i]
    for c,sw,_,_ in N[1:]:
        d=c[3];x,y=c[2],c[0]
        if nx[x]!=y: x,y=y,x
        if nx[x]!=y: raise Exception('order')
        nx[x]=d;pv[d]=x;nx[d]=y;pv[y]=d
    ring=[r0[0]]
    while nx[ring[-1]]!=r0[0]: ring.append(nx[ring[-1]])
    k=len(ring);pos={c:i for i,c in enumerate(ring)};ob=[];tets=[];dm=[];bad=set();nu=0
    for c,sw,fs,d in N:
        t4=[pos[x] for x in c]; q=t4 if not sw else t4[1:]+t4[:1]      # ac side of the q-fan
        # put in circular order, keeping ac / bd as pairs
        s=sorted(t4); pr={frozenset((q[0],q[2]))}
        tets.append(tuple(s) if frozenset((s[0],s[2])) in pr else tuple(s[1:]+s[:1])); dm.append(d)
        for f in range(4):
            kd,m=fs[f]
            if kd<0: continue
            e='q' if (f<2)^bool(sw) else 'p'; t=tuple(sorted(pos[c[x]] for x in FC[f]))
            if kd==10:
                nu+=1
                for a,b in itertools.combinations(t,2): bad.add(frozenset((a,b)))
                continue
            neg=[frozenset((pos[c[EC[z][0]]],pos[c[EC[z][1]]])) for z in range(6) if m>>z&1]
            ob.append(('T',e,t,'5' if not neg else 'X' if len(neg)==3 else '1:%d'%next(iter(neg[0]&neg[1]))))
            if kd in(0,2,5,8):
                mm=[x for x in t if sum((x-u)%k in(1,k-1) for u in t)==2]
                if mm and kd==0: ob.append(('M',e,(mm[0],)+tuple(u for u in t if u!=mm[0])))
                else: ob.append(('H',e,t))
    for a in range(k):
        if frozenset((a,(a+1)%k)) not in bad: ob.append(('S',(a,(a+1)%k)))
    dm=[9 if any(f[0]==10 for f in N[i][2]) else d for i,d in enumerate(dm)]
    return sat.Pattern(0,k,tets,ob),dm,nu
def cost(a):
    Q,cap=a
    try:
        M=resc.RM(Q,{c:1 for c in PRICE},resc.HARD); M.prep('none'); M.kn=[]; M.fn='/dev/null'
        r=M.cheapest(PRICE,cap=cap,tmax=150)
        return r[0],r[1]
    except Exception as e: return 'ERR '+repr(e)[:80],0
def above(r,D): return r[0]=='NEVER' or (r[0]=='CAP' and r[1]>D+.4) or (r[0]=='OK' and r[1]>D+.4)
def slim(a):
    Q,D=a; ob=sorted(Q.objs,key=lambda o:'STHM'.index(o[0])); i=0
    mk=lambda o:sat.Pattern(0,Q.n,Q.tets,o); ok=lambda o:bool([x for x in o if x[0]!='S']) and above(cost((mk(o),D+.5)),D)
    while i<len(ob):
        o=ob[i]; alts=[ob[:i]+ob[i+1:]]
        if o[0]=='T' and o[3]!='*': alts.append(ob[:i]+[o[:3]+('*',)]+ob[i+1:])
        if o[0]=='M': alts+= [ob[:i]+[('H',o[1],o[2])]+ob[i+1:],ob[:i]+[('T',o[1],o[2],'*')]+ob[i+1:]]
        if o[0]=='H': alts.append(ob[:i]+[('T',o[1],o[2],'*')]+ob[i+1:])
        for t in alts:
            if ok(t): ob=t; break
        else: i+=1
    Q=mk(ob); r=cost((Q,3.5)); rho=3 if (r[0]!='OK' or r[1]>=3) else int(round(r[1]))
    return Q,rho,r
def write(Q,rho,idx,fn):
    with open(fn,'a') as f:
        print('pattern',idx,file=f);print('nodes',Q.n,' '.join(','.join(map(str,t)) for t in Q.tets),file=f);print('rho',rho,file=f)
        for o in Q.objs:
            if o[0]=='S': print('S',*o[1],file=f)
            else: print(o[0],o[1],*o[2],*(o[3:]),file=f)
def occ(P,rho,St,dm):
    """does P occur in the star with damage < rho"""
    k=St.n
    if P.n>k or len(P.tets)>len(St.tets): return False
    F={};H=set();Mk=set();S={frozenset(o[1]) for o in St.objs if o[0]=='S'}
    for o in St.objs:
        if o[0]=='T': F[(o[1],frozenset(o[2]))]=o[3]
        elif o[0]!='S': H.add((o[1],frozenset(o[2])))
    T4=[frozenset(t) for t in St.tets]; ac=[frozenset((t[0],t[2])) for t in St.tets]
    if not hasattr(St,'nb_'): St.nb_=nbs(St)
    nb_=St.nb_
    order=[P.tets[0]];left=list(P.tets[1:])
    while left:
        t=next(t for t in left if any(len(set(t)&set(o))==3 for o in order));order.append(t);left.remove(t)
    def cyc(m):
        s=[m[c] for c in sorted(m)];l=len(s);d=sum(s[(i+1)%l]<s[i] for i in range(l));return d==1 or d==l-1 or l<3
    def chk(m,used):
        if sum(dm[i] for i in used)>=rho: return False
        for sw in(0,1):
            e={'p':'pq'[sw],'q':'qp'[sw]};ok=True
            for t,i in zip(order,used):
                if (frozenset((m[t[0]],m[t[2]]))==ac[i])!=(sw==0): ok=False
            for o in P.objs:
                if not ok: break
                if o[0]=='S': ok=frozenset(m[c] for c in o[1]) in S; continue
                key=(e[o[1]],frozenset(m[c] for c in o[2]))
                if key not in F: ok=False
                elif o[0] in 'MH' and key not in H: ok=False
                elif o[0]=='M': ok=all(frozenset((m[o[2][0]],m[x])) in S for x in o[2][1:])
                elif o[0]=='T' and o[3]!='*': ok=F[key]==(o[3] if o[3][0]!='1' else '1:%d'%m[int(o[3][2:])])
            if ok: return True
        return False
    def rec(m,used):
        if len(used)==len(order): return chk(m,used)
        t=order[len(used)];kn=[c for c in t if c in m];img={m[c] for c in kn};rest=[c for c in t if c not in m]
        for i in (range(len(T4)) if not used else {j for u in used for j in nb_[u]}):
            X=T4[i]
            if i in used or not img<=X: continue
            for pr in itertools.permutations(X-img):
                m2={**m,**dict(zip(rest,pr))}
                if len(set(m2.values()))==len(m2) and cyc(m2) and rec(m2,used+[i]): return True
        return False
    return rec({},[])
class M6(M5):
    def __init__(s,*a,**k): super().__init__(*a,**k); s.tree={}; s.nr0=s.h.getNumRow(); s.keys=[]
    def add(s,fe,nd,DM,tr):
        n=s.h.getNumRow()
        if s.star5(fe,nd,DM): s.keys.append((tuple(fe),tuple(nd))); s.tree[s.keys[-1]]=tr; return True
        return False
    def binding(s):
        d=s.h.getSolution().row_dual; return sorted([(-abs(d[s.nr0+i]),k) for i,k in enumerate(s.keys) if abs(d[s.nr0+i])>1e-7],key=lambda x:x[0])
def converge(pat,m,scale,tmax,DM=(1,2,3),want=40,tolr=.003,log=True):
    t0=time.time(); unc=False; n=0
    while time.time()-t0<tmax:
        x=m.solve(); tol=int(scale*abs(x['eps'])*tolr)+2; st,fin=dp(pat,x,DM,x['OM'],scale,want=want,stop=-tol,trees=True,unclean=unc); n+=1
        add=sum(m.add(fe,nd,DM,tr) for k,F,nd,fe,tr in st)
        if not add:
            if unc: print('   runs',n,fin,flush=True); return x,fin,time.time()-t0
            unc=True
    return x,None,time.time()-t0
def readr(fn):
    P=sat.read(fn); r=[int(l.split()[1]) for l in open(fn) if l.startswith('rho')]
    for p,x in zip(P,r): p.rho=x
    return P
def main():
    fn=sys.argv[1]; tmax=float(sys.argv[2]); maxr=int(sys.argv[3]); t0=time.time(); st=fn+'.state'
    known=pickle.load(open(st,'rb')) if os.path.exists(st) else {}
    idx=max([p.idx for p in sat.read(fn)]+[0])+1; rows=[]; resist=set()
    if os.path.exists(fn+'.lp'):
        N=[(p,p.rho) for p in readr(fn) if p.idx>=int(os.environ.get('FIRST','137'))]; rows=[(k,tr) for k,tr in pickle.load(open(fn+'.lp','rb'))[1] if (tr and len(tr)<400000) and not any(occ(Q,r,*parse(tr)[:2]) for Q,r in N)]; print('warm rows',len(rows),flush=True)
    with ProcessPoolExecutor(NP) as ex:
        while time.time()-t0<tmax:
            m=M6(60.0)
            for (fe,nd),tr in rows: m.add(list(fe),nd,(1,2,3),tr)
            x,fin,dt=converge(fn,m,10000000000,1500)
            B=m.binding(); print('%.0fs'%(time.time()-t0),'patterns',idx-1,'eps %.5f'%x['eps'],'gain %.3g'%(x['eps']/840),'OM %.2f'%x['OM'],fin and fin[:40],'converge %.0fs'%dt,'rows',len(m.keys),'binding',[(sum(k[0]) ,k[1]) for d,k in B][:12],flush=True)
            pickle.dump((x,list(m.tree.items())),open(fn+'.lp','wb'))
            new=[]
            todo=[(k,m.tree[k]) for d,k in B if m.tree[k] and k not in resist]
            for k,tr in todo:
                P,dm,nu=parse(tr)
                if new and any(occ(Q,r,P,dm) for Q,r in new): continue
                found=None
                for r in range(1,min(maxr,len(P.tets))+1):
                    c={}
                    for ns in parts(P,r):
                        Q=subL(P,ns); D=sum(dm[i] for i in ns)
                        if D>=3 or not [o for o in Q.objs if o[0]!='S']: continue
                        ke=canon(Q); v=known.get(ke)
                        if v is not None and v<=D: continue
                        c.setdefault((ke,D),(Q,D))
                    ks=sorted(c,key=lambda z:(z[1],c[z][0].n)); 
                    for i in range(0,len(ks),NP*2):
                        Bk=ks[i:i+NP*2]
                        for z,v in zip(Bk,ex.map(cost,[(c[y][0],c[y][1]+.5) for y in Bk])):
                            if v[0]=='OK': known[z[0]]=v[1]
                            if v[0].startswith('ERR'): print(v)
                            if above(v,z[1]) and found is None: found=c[z]
                        if found: break
                    if found: break
                if found: 
                    new.append(('job',ex.submit(slim,found)))
                    # wait here: next stars are tested against it
                    Q,rho,rr=new.pop()[1].result(); write(Q,rho,idx,fn); idx+=1; new.append((Q,rho)); print('   new',idx-1,'rho',rho,'nodes',len(Q.tets),'corners',Q.n,'objects',len(Q.objs),flush=True)
                else: resist.add(k); print('   resists: k',len(P.tets)+3,'damage',dm,'not clean',nu,k[0],flush=True)
            pickle.dump(known,open(st,'wb'))
            if not new: print('ALL BINDING STARS RESIST'); break
            rows=[(k,tr) for k,tr in m.tree.items() if tr and len(tr)<400000 and not any(occ(Q,r,*parse(tr)[:2]) for Q,r in new)]
    print('END')
if __name__=='__main__': main()
