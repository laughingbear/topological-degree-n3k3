from control import *; from lift import *
import time
a,b,c=pak(3,200)
pts,mem=grid(1,range(4),range(4));vec=[dict(a=a,b=lambda j:b(j+10),c=lambda k:c(k+10))[ty](2*l[0]) for ty,l in pts]
def det(M):
    import sympy
    return sympy.Matrix(M).det()
def sg(t):
    d=det([vec[i] for i in t]);return 1 if d>0 else -1
nam=lambda t:tuple(pts[t[1]][1]+pts[t[2]][1])
n=0;cnt={}
for tr in I.combinations(mem,3):
    h=heights(vec,tr)
    if not h or n%40==0:
        t0=time.time();l=lift(sg,tr);k=(h,l,len(set(sum(tr,()))));cnt[k]=cnt.get(k,0)+1
        if cnt[k]<=4: print(h,l,[nam(t) for t in tr],'%.1f'%(time.time()-t0),flush=True)
    n+=1
print(n,cnt)
