import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    src=open('/home/claude/lean707/B361/check.py').read().split('page={3')[0]; exec(src)
want={8:(24,171,147,32),9:(27,211,184,40),10:(30,255,225,50),11:(33,303,270,60),12:(36,355,319,72)}
for m,w in want.items():
    n=m-1; r=check(n,lambda j,k:2*((j-k)//2),1,trials=30)
    mem=sum(j%2==k%2 and (j,k)!=(n,0) for j in range(n+1) for k in range(n+1))
    print(m,r[:3]+(mem,),'page',w,r[:3]+(mem,)==w,r[3],flush=True)
