from base import *
for m in range(2,8):
    N,X,T0,T1,tk,mem,sq,B=Kst(m)
    for k,Bk in enumerate(B):
        old=set(); pr=None
        for (i,j) in sorted(Bk):
            fs=faces([sq[i,j]]); inter=fs&old
            tr=[s for s in inter if len(s)==3]
            j0=max(1,4*k+1-i)
            if old and (not tr or inter!=faces(tr)): print(m,k,(i,j),'j0',j0,'tri',tr,'extra',inter-faces(tr) if tr else inter)
            if old and tr and inter==faces(tr):
                # exactly the described gluing?
                a,b=('a',i),('a',i+1); p,q=('b',j),('b',j+1)
                D1={(a,p,q)}; D2={(a,p,q),(a,b,p)}; D3={(a,b,q)}; D0={(a,b,p)}
                first=min(x for x,_ in Bk)
                if set(tr) not in (D1,D2,D3,D0): print('other',m,k,(i,j),tr)
            old|=fs
