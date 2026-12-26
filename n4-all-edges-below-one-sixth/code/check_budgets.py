# exact check of the budgets of section 4.4 for both certificates (fractions only)
import json,sys
from fractions import Fraction as Fr
for name in ("CERT1","CERT2"):
    w={k:Fr(v) for k,v in json.load(open(f"../data/{name}-weights.json")).items()}
    g=lambda k:w[k]
    eps,c0,al,be,de=map(g,("eps","c0","al","be","de")); OM=g("OM")
    ok=[al+be==c0/2-eps, 3*g("m")<=al-de-c0/2, 2*g("u")+2*g("a1")<=al, g("bs")+3*g("a2")<=al+de,
        4*g("bi")<=al+2*de, g("Xb")+3*g("M")<=al+3*be+de, g("h")+3*g("b2")<=al+3*be+2*de, OM>=0,
        595+4*al+5*be+2*de-c0/2>=45]
    worst=None; bad0=[]
    for a in range(5):
      for lv in (1,-1):
        pos=a+(lv==1); z=4-a; even=(pos%2==0)
        five=(pos==5); one=(pos==1 and lv==-1)
        d=Fr(z,2)+Fr(3,4)*(2*a-4)-3*((a==4)-(a==0))
        for j in range(0,5):
          for n in range(max(0,z-j),min(z,4-j)+1):
            if five: continue                   # pattern (5) has z=0: always clean
            if one and n==0: continue           # clean pattern (1)
            r=0 if one else 1
            s=al+be*z+de*(j-2)-(c0/2 if j==1 else 0)+70*d+21*even-4*r+n*(151-4*be)/4-4*OM
            if j==0: bad0.append(s)
            elif worst is None or s<worst: worst=s
    # degree 4: each fan has one ear that is not clean; the other two triangles are ears (m or u) or OM
    k4=-c0+2*OM+2*min(g("m"),g("u"),OM)
    print(name,all(ok),"least slack of unclean budgets, j>=1:",float(worst),"; j=0:",float(min(bad0)),"; k=4:",float(k4),"; eps/840 =",float(eps/840))
