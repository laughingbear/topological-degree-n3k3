# exact check: (1) 2H + #even = 8D + I - V ; (2) D_s - D_(s-1) = (even_s + s - I_s)/(2s) for averages over all subsets
import subprocess,random,re,sys
sys.argv=['x','0','0']
src=open('/home/claude/round-15/check_average.py').read().split("random.seed(int")[0]; exec(src)
SGN=int(__import__('os').environ.get('SGN','-1')); random.seed(5); bad1=bad2=tot=0
sg=lambda z:(z>0)-(z<0)
while tot<60:
    n=8; X=[]
    while len(X)<n:
        v=[random.gauss(0,1) for _ in range(4)]; r=sum(x*x for x in v)**.5; X.append([round(20000*x/r) for x in v])
    H={}
    for t in comb(range(n),4):
        a,b,c,d=(X[i] for i in t); s=lambda p,q:[x-y for x,y in zip(p,q)]; N=normal(s(b,a),s(c,a),s(d,a)); k=dot(N,a); H[t]=[sg(dot(N,X[e])-k) for e in range(n)]
    if any(H[t][e]==0 for t in H for e in range(n) if e not in t): continue
    C=[[random.randint(-3000,3000) for _ in range(4)] for _ in range(n)]; u=[random.randint(-10**5,10**5) for _ in range(4)]
    D4={t:sg(dot(normal(C[t[0]],C[t[1]],C[t[2]]),C[t[3]])) for t in comb(range(n),4)}
    if 0 in D4.values(): continue
    neg={t:sum(x<0 for x in solve([C[i] for i in t],u)) for t in D4}
    def surf(R): return {t:H[t][next(e for e in R if e not in t)] for t in comb(R,4) if len({H[t][e] for e in R if e not in t})==1}
    def DD(K): return sum(Fr(1,2) for t,o in K.items() if (o*D4[t]>0)==(neg[t]%2==1))
    av={}; ok=True
    for s in range(5,n+1):
        dsum=ev=I=Fr(0); cnt=0
        for R in comb(range(n),s):
            K=surf(R); D=DD(K); cnt+=1; dsum+=D
            if len({i for t in K for i in t})<s: ok=False
            if s>5:
                E=len({e for t in K for e in comb(t,2)}); h=e=Fr(0); it=0
                for v in R:
                    Kv=surf(tuple(i for i in R if i!=v)); it+=len({x for t in Kv for x in comb(t,2)})-(E-len({x for t in K for x in comb(t,2) if v in x}))
                    for T,o in Kv.items():
                        if T in K: continue
                        if (o*D4[T]>0)==(neg[T]%2==1): h+=Fr(1,2)
                        S=tuple(sorted(T+(v,))); q=1
                        for i in range(5): q*=D4[S[:i]+S[i+1:]]
                        i=S.index(v); chi=H[T][v]*(-1)**(4-i); e+= q*chi==SGN
                bad1+=2*h+e!=8*D+it-s; ev+=e; I+=it
        av[s]=(dsum/cnt,ev/cnt,I/cnt)
        if s>5: bad2+=av[s][0]-av[s-1][0]!=(av[s][1]+s-av[s][2])/(2*s)
    tot+=1
print('maps',tot,'violations of (1):',bad1,' of (2):',bad2)
