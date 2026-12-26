from rk import *
random.seed(341)
for M in (1,2,9):
  for m in range(3,11 if M==1 else 7):
    L,S,K,V,E,tri=check(m,M,2,pairs=(m<=(5 if M==1 else 3)))
    mem=[(('A',j-k),('B',j),('C',k)) for j in range(1,m+1) for k in range(1,m+1) if (j-k)%2==0 and not(m%2 and (j,k)==(m,1))]
    assert all(t in tri for t in mem); ee=Counter(e for t in mem for e in itertools.combinations(t,2)); assert max(ee.values())==1
    assert len(mem)==m*m//2 and len(V)==3*m
    print(2,M,m,len(V),len(E),len(K),len(mem),flush=True)
for m in range(3,10):
  F=[(j,k) for j in range(2,m-1) for k in range(2,m-1) if (j-k)%3==2]
  assert 3*len(F)>=(m-3)**2-1
  seen={}; vs=set()
  chs=list(itertools.product([0,1],repeat=len(F))) if len(F)<=4 else [[random.random()<p for _ in F] for p in (0,.2,.5,.8,1)]
  for c in chs:
    c=tuple(map(int,c)); ch=dict(zip(F,c))
    L,S,K,V,E,tri=check(m,1+m%2,3,ch,pairs=(m<=5),rays=8)
    vs.add(frozenset(V)); seen[frozenset(K)]=c
    for (j,k) in F: assert ((('B',j),('C',k+1)) in E)==bool(ch[j,k])
    if not any(c): 
        mem=[(j,k) for j in range(1,m+1) for k in range(1,m+1) if (('A',j-k),('B',j),('C',k)) in tri and (j-k)%3==0]
  assert len(seen)==len(set(chs if isinstance(chs[0],tuple) else map(lambda x:tuple(map(int,x)),chs)))
  assert len(vs)==1 and 3*len(V)<=8*m+9
  print(3,m,'free',len(F),'choices',len(chs),'V',len(V),'members all-down',len(mem),'m^2/3',m*m/3,flush=True)
