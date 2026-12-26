import pat,opt,numpy as np,sys,time
def projtri(X,lab):   # r>s : t>t*, r<s : t<t*
    for (g,i),q in lab.items():
        if g=='a':
            if i=='*': X[q]=[1,0,0,0]
            else:
                nr=np.linalg.norm(X[q]);
                X[q,0]=max(X[q,0],0.02*nr)
                X[q,1]=max(X[q,1],0.02*nr) if i[0]>i[1] else min(X[q,1],-0.02*nr)
def half(X,lab):
    for (g,i),q in lab.items():
        if g=='a' and i!='*': X[q,0]=max(X[q,0],0.02*np.linalg.norm(X[q]))
f=lambda r,s:'*' if r==s else (r,s)
kind,n,tries,steps=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
t0=time.time()
if kind=='tri': r=pat.feas(pat.patt(n,f),tries,steps,pr=projtri)
if kind=='diag': r=pat.feas(pat.patt(n,f),tries,steps,pr=None)
if kind=='block':  # 2n diagonal members, block I x I'
    cells=[(i,i) for i in range(2*n)]+[(i,n+j) for i in range(n) for j in range(n)]
    r=pat.feas(pat.patt(2*n,f,cells),tries,steps,pr=None)
if kind=='upper': # transitive: all r<=s
    cells=[(i,j) for i in range(n) for j in range(i,n)]
    r=pat.feas(pat.patt(n,f,cells),tries,steps,pr=None)
print(kind,n,'FEASIBLE' if r[0] else 'not found','loss %.3g %.0fs'%(r[2],time.time()-t0))
if r[0]: np.save('pat-%s-%d.npy'%(kind,n),r[1])
