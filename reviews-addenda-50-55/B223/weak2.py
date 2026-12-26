import copy
from my import *
Ps=readpat('/home/claude/gap1/B220/work/final137.pat')
for i in (0,1,2,3,4,7,22,29,30,48):
    for j in range(len(Ps[i]['obj'])):
        r={}
        for mode in('told kept','told of object dropped','no told'):
            P=copy.deepcopy(Ps[i]); w=P['obj'].pop(j); tr=[set(map(int,o[2:5])) for o in P['obj'] if o[0]!='S']; g=set(map(int,w[2:5]))
            P['told']=[t for t in P['told'] if any(set(t)<=u for u in tr)]
            if mode=='told of object dropped': P['told']=[t for t in P['told'] if not set(t)<=g]
            if mode=='no told': P['told']=[]
            r[mode]=build(P).solve(60)
        if False in r.values(): print(i,'without',' '.join(w),'| told',Ps[i]['told'],r,flush=True)
