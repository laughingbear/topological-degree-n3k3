import json
from fractions import Fraction as F
w={k:F(v) for k,v in json.load(open('weights.json')).items()}
g=w.get;al,be,de,c0,eps=[w[k] for k in('al','be','de','c0','eps')]
r={'al+be=c0/2-eps':al+be-(c0/2-eps)}
S={'m':al-de-c0/2-3*w['m'],'u':al-2*w['u']-2*w['a1'],'bs':al+de-w['bs']-3*w['a2'],'bi':al+2*de-4*w['bi'],'Xb':al+3*be+de-w['Xb']-3*w['M'],'h':al+3*be+2*de-w['h']-3*w['b2'],'tail>=45':595+4*al+5*be+2*de-c0/2-45,'OM>=0':w['OM'],'151-4be':151-4*be}
D={0:2,1:0,2:1,3:2,4:0};mn=None
for lv in(1,-1):
  for a in range(5):
    for j in range(1,5):
      z=4-a
      for n in range(max(0,z-j),min(z,4-j)+1):
        np=a+(lv>0)
        p5=a==4 and lv>0;p1=a==1 and lv<0
        if p5 or(p1 and n==0): continue
        rr=0 if p1 else 1
        b=al+be*z+de*(j-2)-(c0/2 if j==1 else 0)+70*D[a]+(21 if np%2==0 else 0)-4*rr+n*(151-4*be)/4-4*w['OM']
        if mn is None or b<mn[0]: mn=(b,lv,a,j,n)
print({k:float(v) for k,v in r.items()},{k:float(v) for k,v in S.items()},'all>=0',all(v>=0 for v in S.values()),'OM least slack',float(mn[0]),mn[1:]);print(float(eps/840))
