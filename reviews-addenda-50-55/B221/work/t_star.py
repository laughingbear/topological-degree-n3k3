# end to end: real star, all vector signs free. If every fact of the star (B inside the star) is right, F must be >= 3/25 - or a parity pattern sits in it.
import sys,random,time,glob
from collections import Counter
from geo import *;import sgn,t_real
wt=dict(u=Fr(159,50),a1=Fr(0),a2=Fr(131,50),M=Fr(47,25),Xb=Fr(-2),h=Fr(37,50),b2=Fr(71,50),bs=Fr(-7,50),bi=Fr(227,100),mark=0)
def stars(sh,res,ff,kmax,t1,maxsol=300):
    for (p,q) in sh.E:
        k=sh.E[p,q]
        if k<4 or k>kmax or time.time()>t1:continue
        st=sh.star(p,q);named=[p,q]+st.R;ix={c:i for i,c in enumerate(named)}
        own={frozenset((i+2,(i+1)%k+2)) for i in range(k)}
        S,C,nf,L,la=sgn.clauses(sh,named,own);S.top+=1;a=S.top
        for c in C:S.S.add_clause(c+[-a])
        tri=[(f,v,u,t) for f,v,u in(('p',p,q),('q',q,p)) for t in st.F[f]];n=0
        sides=sorted({e for f,v,u,t in tri for e in I.combinations(t,2) if (e[1]-e[0])%k not in(1,k-1)})
        lit=[L(tuple(sorted((p,q,st.R[x],st.R[y])))) for x,y in sides]
        while n<maxsol and S.S.solve(assumptions=[a]):
            n+=1;m=S.S.get_model();val=lambda l:(m[abs(l)-1]>0)==(l>0);F=Fr(-10);ft=Counter()
            for f,v,u,t in tri:
                c=[st.R[x] for x in t];five=tuple(sorted([v,u]+c));pos=[i for i in five if val(la(five,i))]
                inn=sum((t[(j+1)%3]-t[j])%k not in(1,k-1) for j in range(3));s=t in st.surf[f]
                if len(pos)==5:kd=('mark' if s else 'u',('a1' if s else 'a2'),('bs' if s else 'bi'))[inn-1]
                elif pos==[u]:
                    assert inn==3;kd='Xb' if s else 'h'
                else:
                    assert len(pos)==1 and pos[0]!=v and not s and inn>1;kd='M' if inn==2 else 'b2'
                ft[kd]+=1;F+=wt[kd]
            assert ft['M']+ft['Xb']+ft['h']==2+ft['a1']+ft['a2']+2*ft['bs']+2*ft['bi']
            res['right assignments k=%d'%k]+=1;ff[k]=min(ff.get(k,99),F)
            if F<Fr(3,25):
                pt=[P['id'] for P in t_real.PS if any(True for _ in match(P,st))]
                res['below',k,str(F)]+=1;print('BELOW',k,F,dict(ft),'patterns by position',pt,'V',sh.V,flush=True)
            S.S.add_clause([-a]+[-l if val(l) else l for l in lit])
        S.S.add_clause([-a]);res['stars k=%d'%k]+=1;res['stars with a right assignment k=%d'%k]+=n>0
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]));T=float(sys.argv[2]);t0=time.time();res=Counter();ff={};b='/mnt/user-data/uploads/math-lab/g1arch/nbdata/'
    R=[]
    for f in sorted(glob.glob('rec/**/*V*.txt',recursive=True)):
        P=[[1]+[int(x) for x in re.findall(r'-?\d+',l)] for l in open(f) if not l.startswith('#')];P=[x for x in P if len(x)==5]
        if 8<=len(P)<=18:R.append(P)
    big=len(sys.argv)>4
    if big:
        import glob as g2;R=[]
        for f in g2.glob('rec/**/*.txt',recursive=True):
            P=[[1]+[int(x) for x in re.findall(r'-?\d+',l)] for l in open(f) if not l.startswith('#')];P=[x for x in P if len(x)==5]
            if len(P)>=13:R.append(P)
    L=list(load(b+'neighborly10_4inscribed.txt'));rng.shuffle(L);rng.shuffle(R);n=0
    while time.time()-t0<T:
        n+=1
        if big:
            P=[x[:] for x in rng.choice(R)];sh=Shape(P);w=0
            for _ in range(rng.choice((0,6,15))):
                Y=[x[:] for x in P];i=rng.randrange(len(Y));e=rng.choice((.02,.1,.4));Y[i]=[1]+[round(x*(1+rng.uniform(-e,e))+rng.uniform(-e,e)*200000) for x in Y[i][1:]];U=Shape(Y)
                if U.ok:P,sh=Y,U
        elif n%3==0 and R:sh=Shape(R.pop())
        elif n%3==1:sh=Shape(L.pop())
        else:sh=t_real.shapewalk(rng.choice((9,10,11,12)),rng.choice((10,40)),rng)
        if sh.ok:res['shapes']+=1;res['V=%d'%sh.V]+=1;stars(sh,res,ff,int(sys.argv[3]),t0+T)
    for k in sorted(res,key=str):print(k,res[k])
    print('least F by degree',{k:str(v) for k,v in sorted(ff.items())},'%.0fs'%(time.time()-t0))
