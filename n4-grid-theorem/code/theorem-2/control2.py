import json
from control import *
import pickle
from cegar import images,shape
lib={k:set() for k in ('closed','path','star','one','disj')}
for fn in ('lib_a.pkl','lib2.pkl'):
    try:
        for k,v in pickle.load(open(fn,'rb')).items(): lib[k]|=v
    except Exception as e: print(e)
print({k:len(v) for k,v in lib.items()})
def det4(a,b,c,d):
    M=[a,b,c,d]
    def d3(x,y,z,i,j,k): return x[i]*(y[j]*z[k]-y[k]*z[j])-x[j]*(y[i]*z[k]-y[k]*z[i])+x[k]*(y[i]*z[j]-y[j]*z[i])
    return a[0]*d3(b,c,d,1,2,3)-a[1]*d3(b,c,d,0,2,3)+a[2]*d3(b,c,d,0,1,3)-a[3]*d3(b,c,d,0,1,2)
def libtest(vec,mem,cap=3000):
    import random
    memo={}
    def sg(f):
        if f not in memo: memo[f]=det4(*[vec[i] for i in f])
        return memo[f]
    viol=0;n=0;by={}
    for tr in I.combinations(mem,3):
        k=shape(tr)
        if not lib.get(k): continue
        ims=images(tr);hit=False
        for cl in lib[k]:
            for m in ims:
                v=[(sg(tuple(m[i] for i in f))) for f,b in cl]
                if any(x==0 for x in v): continue
                if all((x>0)==b for x,(f,b) in zip(v,cl)) or all((x<0)==b for x,(f,b) in zip(v,cl)): hit=True
        n+=1
        by.setdefault(k,[0,0]);by[k][0]+=1;by[k][1]+=hit
    return by
if __name__=='__main__':
    for nm in ('GRID-5x9-45','GRID-5x10-49','GRID-6x8-47','grid47'):
        d=json.load(open(f'../shapes/{nm}.json'));v=[tuple(x) for x in d['rays4']]
        print(nm,len(d['members']),libtest(v,[tuple(m) for m in d['members']]),d.get('all_triples_have_common_heights'),flush=True)
    a,b,c=pak(3,200);pts,mem=grid(1,range(4),range(4));vec=[dict(a=a,b=lambda j:b(j+10),c=lambda k:c(k+10))[ty](2*l[0]) for ty,l in pts]
    print('Pak 4x4',libtest(vec,mem))
