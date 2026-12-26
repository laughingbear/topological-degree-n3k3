# 8-corner test of the step-1 mixes: sum over edges of (# 6-subsets of X_ab with hull 4) must be between 7 and 12 times C(V,8)
import json, sys, itertools
from math import comb, lcm
from fractions import Fraction
import planar
def hullsize(P):
    pts=sorted(P)
    def cr(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo=[];up=[]
    for p in pts:
        while len(lo)>=2 and cr(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up)>=2 and cr(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return len(lo)+len(up)-2
def hullsize_slow(P):
    # P integer points; count points that are not inside a triangle of the others (general position)
    def o(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    n=len(P); h=0
    for i in range(n):
        inside=False
        others=[P[j] for j in range(n) if j!=i]
        for a,b,c in itertools.combinations(others,3):
            s1=o(a,b,P[i])>0; s2=o(b,c,P[i])>0; s3=o(c,a,P[i])>0
            if s1==s2==s3: inside=True; break
        if not inside: h+=1
    return h
def h4count(pts,m=6):
    L=1
    for x,y in pts: L=lcm(L,Fraction(x).denominator,Fraction(y).denominator)
    P=[(int(x*L),int(y*L)) for x,y in pts]
    c={}
    for S in itertools.combinations(P,m):
        h=hullsize(S); c[h]=c.get(h,0)+1
    return c
if __name__=="__main__":
  V=int(sys.argv[1]); d=json.load(open(f"mix_V{V}.json"))
  tot={}
  for h,s,x in d["solution"]:
      c=h4count(planar.chained(h,s))
      print(" type",h,s,"6-subset hulls",c)
      for k,v in c.items(): tot[k]=tot.get(k,0)+x*V*v
  C8=comb(V,8)
  print("V",V,"sum over edges of 6-subsets with hull 4 =",tot.get(4,0),"= %.3f x C(V,8); allowed [7,12]; cyclic 12"%(tot.get(4,0)/C8))
  print("hull 3: %.3f, hull 5: %.3f, hull 6: %.3f (x C(V,8))"%(tot.get(3,0)/C8,tot.get(5,0)/C8,tot.get(6,0)/C8))
