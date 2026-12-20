import sys, json, random, math, time, collections
from r77 import *
import f16
def torus(n,p,q,rng,R=10**6,jit=1000):
    return [tuple(int(R*f)+rng.randint(-jit,jit) for f in (math.cos(p*2*math.pi*j/n),math.sin(p*2*math.pi*j/n),math.cos(q*2*math.pi*j/n),math.sin(q*2*math.pi*j/n))) for j in range(n)]
def min_apexes(H, rng):
    qs=[]
    for k in range(len(H)):
        best,_=f16.min_phi_refined(H,k,rng); val,w,pts,X,Y=best
        qs.append(f14.apex_from(H,k,w,pts,X,Y))
    return qs
def run(lab,H,qs,rng,nid=4,pairs=40):
    n=len(H); Hp,HE,x,N=setup(H,qs,rng); r=rv(rng,10**7)
    td=[tip_data(H,k,qs[k],r) for k in range(n)]
    sig=sum(t[0] for t in td); phi=sum(t[1] for t in td)
    idok=0; lws=[]; hits=0
    for _ in range(nid):
        ok,lW,h=full_identity(H,qs,HE,x,N,rng,sig); idok+=ok; lws.append(lW); hits+=h
    st=collections.Counter(); mx={'padm':-99,'radm':-99,'all':-99}; Emax=0; wr=0; ex=[]
    for k in range(n):
        for _ in range(pairs):
            pk=rand_G(N,k,rng); pk1=rand_G(N,(k+1)%n,rng)
            try: d=tip_test(H,qs,k,pk,pk1,HE,N,td[k],rng)
            except Degenerate: d=None
            if d is None: st['degen']+=1; continue
            st['tri_ok']+=d['tri_ok']; st['pent_ok']+=d['pent_ok']; st['n']+=1
            st['padm']+=d['padm']; st['radm']+=d['radm']
            Emax=max(Emax,abs(d['E'])); wr=max(wr,d['wrange'])
            mx['all']=max(mx['all'],d['e'])
            if d['padm']: mx['padm']=max(mx['padm'],d['e'])
            if d['radm']: mx['radm']=max(mx['radm'],d['e'])
            if not d['padm']: ex.append(d['e']-d['ncross']-2)
    return dict(lab=lab,n=n,x=x,sumphi=phi,T=x-phi,id_ok=f'{idok}/{nid}',lW=lws,Wedge_hits_hk=hits,stats=dict(st),max_e=mx,maxabsE=Emax,max_wrange=wr,
                max_nonadm_excess_minus_bound=max(ex) if ex else None)
if __name__=='__main__':
    which=sys.argv[1]; rng=random.Random(int(sys.argv[2]))
    if which=='rec':
        for n in (7,9,11,13):
            H=torus(n,(n-1)//2,(n-3)//2,rng); print(json.dumps(run(f'rec{n}-randq',H,[rv(rng) for _ in H],rng)),flush=True)
            print(json.dumps(run(f'rec{n}-minq',H,min_apexes(H,rng),rng)),flush=True)
    elif which=='rand':
        for n in (8,10,12):
            H=[rv(rng) for _ in range(n)]; print(json.dumps(run(f'rand{n}-randq',H,[rv(rng) for _ in H],rng)),flush=True)
            print(json.dumps(run(f'rand{n}-minq',H,min_apexes(H,rng),rng)),flush=True)
    else:
        for f in sys.argv[3:]:
            H=[tuple(p) for p in json.load(open(f))['H']]
            if f14.xH(H,rng)<0: H=[(-a,b,c,d) for (a,b,c,d) in H]
            t0=time.time(); qs=min_apexes(H,rng)
            print(json.dumps(run(f.split('/')[-1],H,qs,rng,pairs=25)),'t',round(time.time()-t0),flush=True)
