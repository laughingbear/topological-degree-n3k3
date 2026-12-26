import sys,random,itertools,re,ast
sys.path.insert(0,'/home/claude/new-ways/second/S14/py')
from shapes import *
random.seed(7)
def total(C,z):
    n=len(C)
    return all(det([C[i] for i in t]) for t in itertools.combinations(range(n),4)) and all(det([z]+[C[i] for i in t]) for t in itertools.combinations(range(n),3))
def climb(F,n,goal,R,tries):
    for r in range(tries):
        rnd=lambda:[random.randint(-R,R) for _ in range(4)]
        z=rnd(); C=[rnd() for _ in range(n)]; d=degree(F,C,z)
        if d is None: continue
        d=abs(d); st=0
        while st<150:
            i=random.randrange(n); old=C[i]; C[i]=rnd(); e=degree(F,C,z)
            if e is not None and abs(e)>=d:
                if abs(e)>d: st=0
                d=abs(e)
                if d>=goal and total(C,z): return C,z,degree(F,C,z)
            else: C[i]=old
            st+=1
def show(name,P,goal,R=4,tries=4000):
    F=facets(P); N=numbers(P,F); b=climb(F,len(P),goal,R,tries); print(name,N,'P=',P,'F=',F,'map=',b,flush=True)
A=[[1,2,-2,0,2],[1,-1,2,-2,2],[1,-1,1,1,1],[1,-2,1,2,-2],[1,-2,-2,-1,0],[1,2,1,0,-1],[1,-1,-2,1,-2]]
show('A',A,3,tries=300); show('A2',A,2)
B7=[[1,-2,0,-1,0],[1,0,-1,-2,1],[1,-2,2,2,0],[1,2,-1,1,1],[1,-2,2,2,1],[1,-1,1,2,1],[1,-2,0,1,-2]]
show('B',B7,3,tries=600)
for l in open('/home/claude/new-ways/second/S14/py/find8.txt'):
    if "'E3': 9, 'E4': 7, 'E6': 5" in l:
        P=ast.literal_eval(re.search(r'\]? (\[\[1.*?\]\])',l).group(1)); show('D',P,3)
