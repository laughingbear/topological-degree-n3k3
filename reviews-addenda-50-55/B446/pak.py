from real import *
for p,m in ((4,5),(6,6)):
  for s in (1,-1):
    for g in (1,-1):
      for st in (1,2):
        for f in range(-3,4):
          for q,M0 in ((10,0),(1000,50),(1000,0)):
            b={j:(0,q**(2*st*j-1),-(M0+st*j),1) for j in range(1,p+1)}; c={k:(q**(2*st*k),0,M0+st*k,1) for k in range(1,m+1)}
            t={i:s*F(q)**(2*g*st*i+f) for i in range(1-m,p)}
            Mm=[(j,k,j-k) for j in b for k in c]; d=data(b,c,t)
            if d is None: continue
            r=Counter(x[0] for x in check(Mm,*d))
            if not (set(r)&{'S1','S2','S3','S4','S5'}): print('FREE-type',p,m,'time sign',s,'g',g,'step',st,'shift',f,'q',q,'M0',M0,dict(r))
