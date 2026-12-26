from fractions import Fraction as F
W={}
D1=dict(eps='32347/2500000',c0='888803/1000000',al='46824679/10000000',be='-10627513/2500000',de='26507053/10000000',m='264559/500000',u='988651/1000000',a1='541033/400000',a2='17129061/10000000',M='-10729117/10000000',Xb='-22011079/10000000',h='-18114079/10000000',b2='-3192433/10000000',bs='1097227/500000',bi='12479847/5000000',OM='3618799/1250000')
D2=dict(eps='523987/20000000',c0='-31293941/10000000',al='15382337/10000000',be='-31291301/10000000',de='54760403/10000000',m='-791039/1000000',u='-1857823/10000000',a1='9548987/10000000',a2='447273/312500',M='-2351/4000',Xb='-381167/625000',h='-46879/156250',b2='11343163/10000000',bs='27204521/10000000',bi='31225783/10000000',OM='36567207/10000000')
def rep(D):
    v={k:F(x) for k,x in D.items()};al,be,de,c0,m,u,a1,a2,M,Xb,h,b2,bs,bi,OM,eps=(v[k] for k in 'al be de c0 m u a1 a2 M Xb h b2 bs bi OM eps'.split())
    print('al+be-c0/2+eps =',al+be-c0/2+eps,'  eps/840=%.6e'%(eps/840), eps/840)
    B={'5,j1: al-de-c0/2-3m':al-de-c0/2-3*m,'5,j2: al-2u-2a1':al-2*u-2*a1,'5,j3':al+de-bs-3*a2,'5,j4':al+2*de-4*bi,'1,j3':al+3*be+de-Xb-3*M,'1,j4':al+3*be+2*de-h-3*b2}
    for k,x in B.items(): print('  slack',k,x,float(x),'OK' if x>=0 else 'VIOLATED')
    rows=[];DEF=[2,0,1,2,0]
    for lv in(1,-1):
        for a in range(5):
            for j in range(0,5):
                z=4-a;tot=a+(lv>0);even=tot%2==0
                for n in range(max(0,z-j),min(4-j,z)+1): # n<=surface faces, n<=z
                    p5=(a==4 and lv>0);p1=(a==1 and lv<0)
                    if p5: continue
                    if p1 and n==0: continue
                    r=0 if p1 else 1
                    rhs=al+be*z+de*(j-2)-(c0/2 if j==1 else 0)+70*DEF[a]+21*even-4*r+n*(151-4*be)/4
                    rows.append((rhs-4*OM,lv,a,j,n))
    rows.sort();print('  unclean cases',len(rows),'(incl. j=0) least slack',[(str(r[0]),float(r[0]))+r[1:] for r in rows[:4]])
    print('  side condition 595+4al+5be+2de-c0/2 =',float(595+4*al+5*be+2*de-c0/2),'>=45; OM>=0',OM>=0,'151-4be>=0',151-4*be>=0)
    lo=min(m,u);print('  k=4 least: -c0+2OM+2min(m,u) =',float(-c0+2*OM+2*lo), ' G(OOPOQ)=-c0+2m+2u+2M=',float(-c0+2*m+2*u+2*M))
    # V(coef) - 315 >= 0 for V>=7
    co=595+4*al+5*be+2*de-c0/2; print('  70*(..)>=eps V^2 + ',float(co),'V -315; at V=7:',float(7*co-315))
    lhs=-(Xb+M+2*a1); print('  sec3 P883: w(Xb)+w(M)+2w(a1)=',Xb+M+2*a1,'  -m-3eps-G=',-m-3*eps-(-c0+2*m+2*u+2*M), 'diff',float(Xb+M+2*a1+m+3*eps+(-c0+2*m+2*u+2*M)))
    return v
if __name__=='__main__':
    for D in(D1,D2): print('CERT');rep(D)
