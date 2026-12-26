import json; from om3 import *
o=OM(4,3); o.skip=('q0','q5'); o.mem=[m for m in o.mem if o.name[m[1]] not in o.skip]; print(len(o.mem),'members'); r=run(o,100,verbose=False); assert r is False
json.dump([[[o.name[i] for i in E],[[o.name[E[a]],g] for a,g in w]] for E,w in o.cert],open('../out/cert10.json','w')); print(len(o.cert))
