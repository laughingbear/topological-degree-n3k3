import re
from fractions import Fraction as F
from itertools import product
page=open('P881-page-exact.md').read()
sec=page[page.index('## 8. The data'):page.index('## 9.')]
names='c0 al be de m u a1 a2 M Xb h b2 bs bi OM'.split()
pg={n:F(re.search(r'[ ,]'+n+r' = (-?\d+/\d+)',sec).group(1)) for n in names+['eps']}
st=open('/home/claude/lean707/proj/Priced/Statement.lean').read();st=st[st.index('def cert1'):]
le={a:F(b.replace(' ','')) for a,b in re.findall(r'(\w+) := (-?\d+ / \d+)',st)}
w=open('/home/claude/lean707/proj/Priced/C1Table.lean').read();w=w[w.index('def wI1'):w.index('def t0')]
wi={a:int(b) for a,b in re.findall(r'(\w+) := (-?\d+)',w)}
print('cert1 = page:',all(le[n]==pg[n] for n in names),len(le)); print('wI1 = 10^7*page:',all(wi[n]==pg[n]*10**7 for n in wi),len(wi))
g=pg;eps=g['c0']/2-g['al']-g['be'];print('eps',eps==g['eps'],float(eps/840))
hf=g['c0']/2
for n,s in dict(j1=g['al']-g['de']-hf-3*g['m'],j2=g['al']-2*g['u']-2*g['a1'],j3=g['al']+g['de']-g['bs']-3*g['a2'],j4=g['al']+2*g['de']-4*g['bi'],x3=g['al']+3*g['be']+g['de']-g['Xb']-3*g['M'],x4=g['al']+3*g['be']+2*g['de']-g['h']-3*g['b2']).items(): print(n,float(s))
mn=[]
for s,a,j,n in product((0,1),range(5),range(1,5),range(5)):
    z=4-a
    if n<z-j or n+j>4 or n>z: continue
    good=(s==1 and a==4)or(s==0 and a==1)
    if good and n==0: continue
    v=g['al']+g['be']*z+g['de']*(j-2)-(hf if j==1 else 0)+70*{0:2,1:0,2:1,3:2,4:0}[a]+(21 if (a+s)%2==0 else 0)-(0 if good else 4)+n*(151-4*g['be'])/4
    mn.append((v-4*g['OM'],s,a,j,n))
print('OM slack',[(float(x[0]),)+x[1:] for x in sorted(mn)[:3]])
print('45 <=',float(595+4*g['al']+5*g['be']+2*g['de']-hf))
