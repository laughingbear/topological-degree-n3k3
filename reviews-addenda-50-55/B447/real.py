# exact control: real free table of Z_2^2; and H, C15 with common heights
import numpy as np, itertools as I, sys, time
from fractions import Fraction as Fr
from f2 import *
def det(M):
    M=[r[:] for r in M];n=len(M);d=1
    if n==1:return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(n) if M[0][j])
pairs=[]
for S,T in I.combinations(MEM,2):
    sh=set(S)&set(T); pairs.append((sorted(sh),sorted(set(S)-sh),sorted(set(T)-sh)))
def viol(X):
    v={}
    for s in I.combinations(range(12),4):
        d=det([[int(t) for t in X[i]] for i in s]); 
        if d==0: return None
        v[var[s]]=d>0
    tr=lambda l: v[abs(l)]==(l>0)
    return sum(not any(tr(l) for l in c) for c in Gc),sum(not any(tr(l) for l in c) for c in Fc),sum(not any(tr(l) for l in c) for c in Ec)
Gc=G();Fc=F();Ec=E(W1+W2)
rng=np.random.default_rng(int(sys.argv[1]))
# functional f_k in R^4 for each pair, points X in R^4 (last coordinate free): hinge loss, Adam
sg=np.zeros((120,12));eq=np.zeros((120,12))
for k,(s,a,b) in enumerate(pairs):
    sg[k,a]=1;sg[k,b]=-1
    eq[k,s]=1
t0=time.time();tr=0
while time.time()-t0<float(sys.argv[2]):
    tr+=1
    X=rng.normal(size=(12,4));Y=rng.normal(size=(120,4))
    m=[np.zeros_like(X),np.zeros_like(Y)];v=[np.zeros_like(X),np.zeros_like(Y)]
    for it in range(1,6001):
        Xn=X/np.linalg.norm(X,axis=1,keepdims=True);X=Xn
        V=Y@X.T
        h=np.maximum(0,0.05-sg*V)*(sg!=0)
        R=-2*h*sg+2*20*eq*V
        L=(h**2).sum()+20*(eq*V**2).sum()
        gX=R.T@Y;gY=R@X
        lr=0.02*(0.1**(it/6000))
        for j,(A,gr) in enumerate(((X,gX),(Y,gY))):
            m[j]=.9*m[j]+.1*gr;v[j]=.999*v[j]+.001*gr*gr
            A-=lr*(m[j]/(1-.9**it))/(np.sqrt(v[j]/(1-.999**it))+1e-9)
        if it%1500==0:
            Z=np.rint(X*10**5).astype(int).tolist(); r=viol(Z)
            if r and r[1]==0: print('FREE real',r,'try',tr,Z,flush=True);sys.exit()
    print(tr,round(L,5),r,flush=True)
