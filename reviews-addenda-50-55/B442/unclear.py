from fractions import Fraction as F
for M in (1,2):
  for m in range(4,11):
    q=4*(M+m);b={j:F(q**(2*j-1),M+j) for j in range(1,m+1)};be={j:F(1,M+j) for j in b};c={k:F(q**(2*k),M+k) for k in b};ga=be
    T=[F(q)**(2*i) for i in range(-(m-1),m) if (i%2==0)]
    ms=[(b[j]-c[k]*u)/(be[j]+ga[k]) for j in b for k in c for u in(T[0],T[-1])];lo,hi=min(ms),max(ms)
    n=sum(1 for j in b for l in b if j<l and not lo<=(b[j]-b[l])/(be[j]-be[l])<=hi)
    # members only in I
    ms2=[(b[j]-c[k]*F(q)**(2*(j-k)))/(be[j]+ga[k]) for j in b for k in c if (j-k)%2==0]
    n2=sum(1 for j in b for l in b if j<l and not min(ms2)<=(b[j]-b[l])/(be[j]-be[l])<=max(ms2))
    print(M,m,'clear pairs (I as defined)',n,'| I from member slopes only',n2,'of',m*(m-1)//2)
