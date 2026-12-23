import itertools
R=[(0,5,1,4,2,3),(0,8,1,7,2,6),(0,9,3,7,4,6),(1,9,3,8,5,6),(2,9,4,8,5,7),(0,12,1,11,2,10),(0,13,3,11,4,10),(1,13,3,12,5,10),(2,13,4,12,5,11),(0,14,6,11,7,10),(1,14,6,12,8,10),(2,14,7,12,8,11),(3,14,6,13,9,10),(4,14,7,13,9,11),(5,14,8,13,9,12)]
def ok(x): return all(not((x[a]^x[b])!=(x[c]^x[d]) and (x[a]^x[b])==(x[e]^x[f])) for a,b,c,d,e,f in R)
S=[x for x in itertools.product((0,1),repeat=15) if ok(x)]
print(len(S))
def gB(A,B,X,Y,Z): return (-1 if B else 1) if A!=B and X==B and Y!=B and Z==B else 0
n=lambda t:1-t
for s in (1,-1):
  bad=0
  for x in S:
    l=gB(x[1],x[2],x[12],x[8],x[5])-gB(x[0],x[2],x[11],x[7],x[4])+gB(x[0],x[1],x[10],x[6],x[3])
    r=gB(n(x[13]),n(x[14]),x[12],x[11],x[10])-gB(n(x[9]),n(x[14]),x[8],x[7],x[6])+gB(n(x[9]),n(x[13]),x[5],x[4],x[3])
    bad+= l!=s*r
  print(s,bad)
def gt(A,B,X,Y,Z): return gB(A,B,X,Y,Z)+gB(n(A),n(B),X,Y,Z)
def U(A,B,X,Y,Z):
  # -g(a,b,-c)+g(a,-b,-c)+g(-a,-b,c)-g(-a,b,c)
  return -gB(n(A),n(B),n(X),n(Y),Z)+gB(A,B,X,n(Y),n(Z))+gB(A,B,n(X),n(Y),Z)-gB(n(A),n(B),X,n(Y),n(Z))
for v in itertools.product((0,1),repeat=5):
  A,B,X,Y,Z=v
  e=0 if A==B else (-1 if B else 1)
  al=(X==B); ga=(Z==B)
  assert U(*v)==(e if al!=ga else 0),v
def F(ku,kv,kw,uv,vw,uw):
  t=lambda p,q,m:2*U(p,q,m[1],m[2],m[0])+2*gt(p,q,m[1],m[2],m[0])
  cr=0 if ku==kw else (2 if uw[2]==0 else 1)
  ph=lambda p,q,m: 0 if p!=q or m[2]==1 or (m[0]==0 and m[1]==0) else (1 if p else -1)
  return t(ku,kv,uv)+t(kv,kw,vw)+2*gt(ku,kw,uw[1],uw[2],uw[0])+cr+ph(kv,kw,vw)-ph(ku,kv,uv)
m=max(F(x[0],x[1],x[2],(x[3],x[10],x[6]),(x[5],x[12],x[8]),(x[4],x[11],x[7]))+F(n(x[9]),n(x[13]),n(x[14]),(x[3],x[5],x[4]),(x[10],x[12],x[11]),(x[6],x[8],x[7])) for x in S)
print("max",m)
