import re
s=open('t2.py').read()
s=re.sub(r"for nx in \(0,1\):.*?(?=# exchange form)","",s,flags=re.S)
exec(s)
# V' and W' from the linear certificate (own hand proof), x,tau>0: S'(D)=w.q-rho*tau-sg*x
l,m,sg,rh,a,O,x,tau,wp,wpf,wq,wqf=Reals('l m sg rh a O x tau wp wpf wq wqf')
g=[z>0 for z in (l,m,sg,rh,a,O,x,tau)]+[l*rh-m*sg>0, wp==l*wpf+m*wqf, wq==sg*wpf+rh*wqf]
S=wq-rh*tau-sg*x
prove("V' D12",g+[a*(1-rh)>sg, wq>=tau,tau>=a*x, S<0],60)
prove("V' D23",g+[l+m*O<1, wp>=x,x>=wpf,wqf>=tau,tau>=wq,tau<=O*x, S<0],60)
prove("W' D12",g+[l+m*O>1, wp<=x,x<=wpf,wqf<=tau,tau<=wq,tau>=O*x, S>0],60)
prove("W' D23",g+[a*(1-rh)<sg, wq<=tau,tau<=a*x, S>0],60)
