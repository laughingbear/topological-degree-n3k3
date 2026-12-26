import json,sys
from math import comb
import planar
from sub8 import h4count
V=int(sys.argv[1]); d=json.load(open(f"mix_V{V}.json")); tot={}
for h,s,x in d["solution"]:
    c=h4count(planar.chained(h,s),5)
    for k,v in c.items(): tot[k]=tot.get(k,0)+x*V*v
print("V",V,"5-subset hull sums / C(V,7):",{k:v/comb(V,7) for k,v in sorted(tot.items())},"(7-corner rule: 7,7,7)")
