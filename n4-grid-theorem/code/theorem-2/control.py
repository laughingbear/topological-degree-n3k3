import json,random,sys
from circ import *
random.seed(1)
def pak(M0,q,eps=10**400):
    P=lambda v:tuple(x*eps+random.randint(-9**9,9**9) for x in v)
    memo={}
    def mk(g):
        def h(i):
            if (g,i) not in memo:
                memo[g,i]=P({'b':lambda j:(1,-(M0+j),0,q**(2*j-1)),'c':lambda k:(1,M0+k,q**(2*k),0),'a':lambda i:(0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1)}[g](i))
            return memo[g,i]
        return h
    return mk('a'),mk('b'),mk('c')
def test(name,pts,mem,vec,hom,r,xs,ys):
    H=Homog(pts,r,xs,ys,4,hom)
    for T,U in I.combinations(mem,2):H.free(T,U)
    for f in I.combinations(range(len(pts)),4): H.chi(f)
    print(name,'free',evaluate(H,vec)[0],end=' ')
    add_circles(H,mem);e,bad,val=evaluate(H,vec);print('| with circles',e,flush=True)
    return H,bad
if __name__=='__main__':
    a,b,c=pak(3,200)
    pts,mem=grid(2,range(2),range(2));f=lambda l:2*(5*l[0]+l[1])
    vec=[dict(a=a,b=lambda j:b(j+20),c=lambda k:c(k+20))[ty](f(l)) for ty,l in pts]
    H,bad=test('Pak 2-digit',pts,mem,vec,True,2,range(2),range(2))
    d=json.load(open('../shapes/GRID-5x9-45.json'));cn=d['corner_names'];cn=[tuple(x) if isinstance(x,list) else x for x in cn];print(cn[:3],cn[-2:],d['members'][:2])
    ix={str(x):i for i,x in enumerate(cn)}
    M=set(tuple(sorted(m)) for m in d['members'])
    print(len(M))
    json.dump(None,sys.stdout)
