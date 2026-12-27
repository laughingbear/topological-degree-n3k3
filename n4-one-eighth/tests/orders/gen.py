import sys,random,itertools
def out(name,n,o): print(name,n,len(o),' '.join('%d %d'%c for c in o))
S4=[(0,0),(0,1),(1,0),(1,1)];PAT={'Z':(0,1,2,3),'Round':(0,1,3,2),'Diag':(0,3,1,2)}
def reg(p,k):
    if k==0:return [(0,0)]
    s=reg(p,k-1);h=2**(k-1);return [(h*S4[q][0]+a,h*S4[q][1]+b) for q in PAT[p] for a,b in s]
def hil(k):
    n=1<<k;r=[]
    for d in range(n*n):
        t=d;x=y=0;s=1
        while s<n:
            rx=1&(t//2);ry=1&(t^rx)
            if ry==0:
                if rx==1:x,y=s-1-x,s-1-y
                x,y=y,x
            x+=s*rx;y+=s*ry;t//=4;s*=2
        r.append((x,y))
    return r
def var(A,B,rng,round_only):   # halves change from block to block
    if len(A)==1 or len(B)==1: r=[(a,b) for a in A for b in B];rng.shuffle(r);return r
    A=A[:];B=B[:];rng.shuffle(A);rng.shuffle(B);h=len(A)//2;g=len(B)//2;X=[A[:h],A[h:]];Y=[B[:g],B[g:]]
    p=rng.choice([(0,1,3,2),(0,2,3,1),(3,1,0,2),(1,0,2,3)]) if round_only else rng.sample(range(4),4)
    return [c for q in p for c in var(X[q//2],Y[q%2],rng,round_only)]
def rowlex(n): return [(a,b) for a in range(n) for b in range(n)]
def mirror(U,V): # P1106: blocks UixVj at the same time as UjxVi, mixed; recursive with 4 parts
    n=len(U)
    if n==1: return []
    m=4 if n%4==0 else n
    h=n//m;Us=[U[i*h:(i+1)*h] for i in range(m)];Vs=[V[i*h:(i+1)*h] for i in range(m)];r=[]
    for i in range(m):
        for j in range(m-1,i,-1):
            x=full(Us[i],Vs[j]);y=full(Us[j],Vs[i]);k=max(len(x),len(y))
            for t in range(k): r+=x[t:t+1]+y[t:t+1]
    return r
def full(U,V):
    if len(U)==1: return [(U[0],V[0])]
    return mirror(U,V)
for k in (2,3,4):
    for p in PAT: out('regular_'+p,2**k,reg(p,k))
    out('Hilbert',2**k,hil(k))
for n in (8,16): out('row_by_row(control)',n,rowlex(n)); out('sum_order_a+b',n,sorted(rowlex(n),key=lambda c:(c[0]+c[1],c[0])))
for sd in range(4):
    for n in (8,16):
        out('halves_change_seed%d'%sd,n,var(list(range(n)),list(range(n)),random.Random(sd),False));out('halves_change_round_only_seed%d'%sd,n,var(list(range(n)),list(range(n)),random.Random(sd),True))
for n in (4,16,64): out('mirror_block',n,mirror(list(range(n)),list(range(n))))
