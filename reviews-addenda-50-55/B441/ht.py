import sys,subprocess,time,itertools
from circ import circle
from fam import mem
def hf(S,ray):
    """common heights? rows: 4 per member + 1 per corner + 1. Dantzig with exact ints; Bland after stall"""
    V=sorted({p for t in S for p in t});vi={p:i for i,p in enumerate(V)};k=len(S);R=4*k+len(V)+1;cols=[]
    for i,t in enumerate(S):
        for p in V:
            c=[0]*R
            if p not in t:
                for r in range(4):c[4*i+r]=ray[p][r]
                c[4*k+vi[p]]=-1;c[-1]=1;cols.append(c)
            else:
                for s in(1,-1):
                    c=[0]*R
                    for r in range(4):c[4*i+r]=s*ray[p][r]
                    c[4*k+vi[p]]=-s;cols.append(c)
    return cols,R
def solve(cols,R,tl):
    # integer pivoting, revised on columns = full tableau; returns feasible?
    n=len(cols);T=[[c[r] for c in cols]+[1 if r==R-1 else 0] for r in range(R)]
    # equality rows with rhs 0: first eliminate (basis may be any sign as rhs 0 -> still need x>=0) => use phase 1 w/o artificial columns
    z=[sum(T[i][c] for i in range(R)) for c in range(n+1)];D=1;bas=[n+i for i in range(R)];t0=time.time();it=0
    while True:
        e=next((c for c in range(n) if z[c]>0),-1)
        if e<0: return z[n]==0,it
        l=-1
        for i in range(R):
            a=T[i][e]
            if a>0:
                if l<0:l=i
                else:
                    x=T[i][n]*T[l][e]-T[l][n]*a
                    if x<0 or(x==0 and bas[i]<bas[l]):l=i
        p=T[l][e];L=T[l];old=bas[l]
        for i in range(R):
            if i!=l:
                f=T[i][e];Ti=T[i]
                T[i]=[(p*a-f*b)//D for a,b in zip(Ti,L)] if f else ([p*a//D for a in Ti] if p!=D else Ti)
        f=z[e];z=[(p*a-f*b)//D for a,b in zip(z,L)]
        if old>=n: pass
        D=p;bas[l]=e;it+=1
        if time.time()-t0>tl:return None,it
def fams(m,secs,seeds):
    for s in seeds:
        o=subprocess.run(['./ls',str(m),str(secs),str(s)],capture_output=True,text=True).stdout
        yield s,[tuple(map(int,x.split(','))) for x in o.split(':')[1].split()]
if __name__=='__main__':
    m=int(sys.argv[1]);tl=float(sys.argv[2]);q=4*(1+m)
    for s,F in fams(m,0.5,range(1,int(sys.argv[3])+1)):
        ray={};S=[]
        for a,b in F:
            i=a-b;ray['A',i]=(0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1);ray['B',a]=(q,-(1+a)*q,0,q**(2*a));ray['C',b]=(1,1+b,q**(2*b),0)
            S.append((('A',i),('B',a),('C',b)))
        r,it=solve(*hf(S,ray),tl);print('m',m,'seed',s,'size',len(F),'common heights',None if r is None else (not r),'pivots',it,flush=True)
