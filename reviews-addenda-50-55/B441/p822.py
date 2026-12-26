# P822 sphere rebuilt from P922 text: rays, stripes, cones. exact ints
import itertools
def det4(M):
    def d3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    s=0
    for k in range(4):
        r=[[row[j] for j in range(4) if j!=k] for row in M[1:]]
        s+=(-1)**k*M[0][k]*d3(*r)
    return s
def rays(m,M):
    q=4*(M+m); R={}
    e=2*(m+2)
    def pw(x): return x
    for j in range(1,m+1): R['B',j]=(1,-(M+j),0,q**(2*j-1))
    for k in range(1,m+1): R['C',k]=(1,M+k,q**(2*k),0)
    lo=-(m+1)
    for i in range(-(m-1)-((m-1)%2),m):
        if i%2==0:
            R['A',i]=(0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1)
    return R
def stripes(m):
    S={}
    for b in range(1,m):
        for c in range(1,m):
            d=b-c; i=d if d%2==0 else d-1
            S.setdefault(i,[]).append((('B',b),('B',b+1),('C',c),('C',c+1)))
    return S
def bd(tets):
    cnt={}
    for t in tets:
        for k in range(4):
            f=t[:k]+t[k+1:]; cnt.setdefault(f,[]).append(t[k])
    return {f:v[0] for f,v in cnt.items() if len(v)==1}
if __name__=='__main__':
    for m,M in((4,1),(5,1),(6,2)):
        R=rays(m,M);S=stripes(m)
        print(m,sorted(S), [k for k in R if k[0]=='A'])
        for i in sorted(S):
            B=bd(S[i]); out=[]
            for f,o in B.items():
                a=det4([R[x] for x in f]+[R['A',i]]); b=det4([R[x] for x in f]+[R[o]])
                out.append((''.join(x[0]+str(x[1]) for x in f),'far' if a*b>0 else 'near' if a*b<0 else 'zero'))
            print(i,out)
