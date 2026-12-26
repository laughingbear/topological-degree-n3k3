import subprocess,re,sys
good=set(eval(l) for l in subprocess.run(['python3','ord3.py'],capture_output=True,text=True).stdout.splitlines() if l.startswith('('))
print(len(good));cnt=[0]
def ok(o,n,N):   # o: list order small..large of 0..n (n new); check 5-APs ending at n
    pos={x:i for i,x in enumerate(o)}
    d=1
    while n-4*d>=0:
        ap=[n-4*d+d*i for i in range(5)];q=tuple(sorted(range(-2,3),key=lambda z:pos[ap[z+2]]))
        if q not in good: return False
        d+=1
    return True
best=[0,None];nodes=[0]
def rec(o,n,N):
    nodes[0]+=1
    if n>best[0]: best[0]=n;best[1]=o[:];print('length',n,o,flush=True)
    if n==N or nodes[0]>3000000: return n==N
    for p in range(n+1):
        q=o[:p]+[n]+o[p:]
        if ok(q,n,N) and rec(q,n+1,N): return True
    return False
r=rec([],0,int(sys.argv[1]));print(r,nodes)
