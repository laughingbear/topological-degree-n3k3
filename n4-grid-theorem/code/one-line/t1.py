import random,json,time
from circ import *
random.seed(1)
st={}
t0=time.time()
def rnd(lac):
    return F(random.randint(1,40)) if not lac else F(3)**random.randint(-5,5)*random.randint(1,3)
n=0;bad=0
while time.time()-t0<60:
    lac=random.random()<.5
    pos=([rnd(lac) for _ in range(3)],[rnd(lac) for _ in range(3)],[F(random.randint(-20,20)) for _ in range(3)],[rnd(lac) for _ in range(3)],[F(random.randint(-20,20)) for _ in range(3)])
    if any(len(set(p))<3 for p in pos): continue
    M=[(random.randrange(3),random.randrange(3),random.randrange(3)) for _ in range(3)]
    if any(sum(x==y for x,y in zip(M[a],M[b]))>1 for a,b in((0,1),(0,2),(1,2))): continue
    R=rays_of(pos); T=[names(m) for m in M]
    a=circle_general(T,R); b=circle_nf(M,pos)
    c=[crossing_general(T[x],T[y],R)==crossing_nf(M[x],M[y],pos) for x,y in((0,1),(0,2),(1,2))]
    free=not any(crossing_general(T[x],T[y],R) for x,y in((0,1),(0,2),(1,2)))
    n+=1; bad+=(a!=b)+(not all(c)); st[(free,a)]=st.get((free,a),0)+1
print(n,'triples, disagreements',bad,'(free,circle) counts',st)
g=json.load(open('../GRID-7x7-47-members-no-circle.json')); print(g.keys(),len(g['rays'])); print({k:(v if k!='rays' else '') for k,v in g.items()})
