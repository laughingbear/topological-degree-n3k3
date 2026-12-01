"""'Moving the pair': start from maps that have (b,b,0) at an EVEN distance (my control hits + the authors' data/found*.json),
in every cyclic rotation and reflection of the labels, and anneal S for the pair (0,dt) at ODD distance dt (C4), even V.
Usage: seeded.py V dt seconds seed"""
import sys, json, glob, numpy as np
from core import *
from search import run
V,dt,secs,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4])
seeds=[]
for fn in glob.glob(f'out/search_V{V}_d*_gen_s*.json'):
    for h in json.load(open(fn))['hits']: seeds.append(np.array(h['P']))
for fn in glob.glob(PKG+'/data/found*.json'):
    for Ci,U in json.load(open(fn)):
        if len(Ci)==V: seeds.append(np.array(Ci,float))
init=[]
for C in seeds:
    for r in range(V):
        init.append(np.roll(C,r,axis=0)); init.append(np.roll(C[::-1],r,axis=0)*np.array([1,1,1,-1.0]))
        init.append(np.roll(C,r,axis=0)*np.array([1,1,1,-1.0])); init.append(np.roll(C[::-1],r,axis=0))
R=run(V,dt,secs,seed,False,init=init)
R['nseeds']=len(seeds); print(json.dumps({k:v for k,v in R.items() if k!='hits'})); json.dump(R,open(f'out/seeded_V{V}_d{dt}_s{seed}.json','w'))
