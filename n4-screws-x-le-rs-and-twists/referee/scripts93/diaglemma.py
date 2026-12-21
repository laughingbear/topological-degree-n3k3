# Step 3: Diagonal Lemma  |sin(eqX)|/sin(qX) <= sin(eX)/sin X, X=pi/N, 1<=e,q<=N-1; equality only if e or q in {1,N-1}
# Part A: mpmath.iv (rigorous intervals), ALL e,q, N=2..NIV.  Part B: float64 all e,q, N=2..500 (exploration).
import sys, numpy as np, time
from mpmath import iv
iv.dps=30
NIV=int(sys.argv[1]) if len(sys.argv)>1 else 120
t0=time.time(); worst=None; nfail=0; neq_bad=0; ncases=0
for N in range(2,NIV+1):
    X=iv.pi/N; sX=iv.sin(X)
    S=[iv.sin(j*X) for j in range(0,N*N+1)] if N<=40 else None
    for e in range(1,N):
        R=iv.sin(e*X)/sX
        for q in range(1,N):
            L=abs(iv.sin((e*q)*X))/iv.sin(q*X)
            d=R-L; ncases+=1
            eqcase = e in (1,N-1) or q in (1,N-1)
            if eqcase:
                # equality expected exactly: |sin(eqX)|=sin(qX)*... check d contains 0 and is tiny
                if not (d.a<=0<=d.b and d.b-d.a<1e-20): neq_bad+=1
            else:
                if not d.a>0: nfail+=1; print('FAIL/UNDECIDED',N,e,q,d)
                if worst is None or d.a<worst[0]: worst=(float(d.a),N,e,q)
print('iv: N=2..%d, %d (N,e,q) cases, strict-case failures %d, equality cases not certified as equality %d'%(NIV,ncases,nfail,neq_bad))
print('iv: smallest certified lower bound of the margin sin(eX)/sinX - |sin(eqX)|/sin(qX) off the equality cases:',worst)
print('time',time.time()-t0)
# float part
worstf=(9,0,0,0); bad=0
for N in range(4,501):
    X=np.pi/N; e=np.arange(1,N)[:,None]; q=np.arange(1,N)[None,:]
    R=np.sin(e*X)/np.sin(X); L=np.abs(np.sin(((e*q)%(2*N))*X))/np.sin(q*X)
    d=R-L; mask=~((e==1)|(e==N-1)|(q==1)|(q==N-1))
    if (d[mask]<=1e-9).any(): bad+=1
    i=np.argmin(np.where(mask,d,9)); m=np.where(mask,d,9).flat[i]
    if m<worstf[0]: worstf=(m,N,int(e.flat[i//(N-1)]),int(q.flat[i%(N-1)]))
    if N in (50,100,200,300,500): print(' float N=%d min margin off equality cases %.6g'%(N,np.where(mask,d,9).min()))
print('float N=4..500: N with margin<=1e-9 off equality:',bad,' overall min',worstf)
