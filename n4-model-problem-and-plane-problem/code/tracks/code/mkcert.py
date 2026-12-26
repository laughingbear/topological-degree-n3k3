import json,sys; from om2 import *
o=OM(4,3); r=run(o,100); assert r is False
c=[[[o.name[i] for i in E],[[o.name[E[a]],g] for a,g in w]] for E,w in o.cert]
json.dump(c,open('../out/cert43.json','w')); print(len(c),'rule uses saved')
