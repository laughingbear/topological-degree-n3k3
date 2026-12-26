# the lowest stars (and random ones) with 20..60 corners that the automaton prints: direct matcher + F from counted objects. seed seconds
import random,sys,subprocess,time,trees,sat
from brute import occurs,signs,tree
from fractions import Fraction as Q
random.seed(int(sys.argv[1]));t0=time.time();PS=sat.read('patterns.pat');A=list(map(int,open('weights.txt').read().split()));n=0;low=[];fn='wb%s.txt'%sys.argv[1];seen=set();bn={};first=True
while time.time()-t0<float(sys.argv[2]):
    w=A if first else [0]+[round(x*random.uniform(.7,1.3))+random.randint(-12,12) for x in A[1:]];first=False
    open(fn,'w').write(' '.join(map(str,w)))
    o=subprocess.run(['./starfix','fix','patterns.pat',fn,'eps','1000000000','want','3000','rounds','17','trees'],capture_output=True,text=True,env={'OMP_NUM_THREADS':'1'}).stdout.splitlines()
    C={}
    for l in o:
        if l.startswith('tree') and 17<=len(l.split())-1<=57 and l not in seen:
            f=trees.parse(l);F=Q(A[0]+sum(a*b for a,b in zip(A[1:],f[5])),10);C[l]=(F,f)
    L=sorted(C,key=lambda l:C[l][0]);pick=L[:25]+random.sample(L,min(15,len(L)))
    for l in pick:
        if l in seen or time.time()-t0>float(sys.argv[2]): continue
        seen.add(l);F,(k,T4,Fn,neg,surf,fe)=C[l]
        assert set(map(frozenset,tree(Fn[0],Fn[1],range(k))))==set(T4)
        h=[P.idx for P in PS if occurs(P,k,T4,Fn,neg,surf)];assert not h,(l,h);assert F>=Q(1,10),l
        n+=1;low.append(F);bn[k//10*10]=min(bn.get(k//10*10,F),F)
print('stars',n,'with 20..60 corners, none contains a pattern; least F',float(min(low)),'by size',{k:float(x) for k,x in sorted(bn.items())})
