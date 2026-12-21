# Step 2 of Theorem B+: det[p_t1..p_t4] vs 2*D(t1..t4); exact symbolic check with sympy
import sympy as sp, random, math
g,x0=sp.symbols('gamma x0',real=True)
t=sp.symbols('t1:5',real=True)
A=g-x0; B=g+x0
def p(tt,norm=True):
    v=[sp.cos(A*tt),sp.sin(A*tt),sp.cos(B*tt),sp.sin(B*tt)]
    return [c/sp.sqrt(2) for c in v] if norm else v
M=sp.Matrix([p(tt) for tt in t]).T   # columns p_t
det=M.det()
s=lambda i,j: sp.sin(x0*(t[j]-t[i]))
D=(s(0,1)*s(2,3)*sp.cos(g*(t[2]+t[3]-t[0]-t[1]))
  -s(0,2)*s(1,3)*sp.cos(g*(t[1]+t[3]-t[0]-t[2]))
  +s(0,3)*s(1,2)*sp.cos(g*(t[1]+t[2]-t[0]-t[3])))
diff=sp.simplify(sp.expand_trig(sp.expand(sp.trigsimp(det-2*D))))
print('normalised (1/sqrt2) det - 2D simplifies to:',diff)
# numeric cross-check at random real points incl. unsorted t's
f=sp.lambdify((g,x0)+t,det-2*D,'mpmath')
import mpmath; mpmath.mp.dps=40
mx=0
for _ in range(2000):
    vals=[mpmath.mpf(random.uniform(-3,3)) for _ in range(6)]
    mx=max(mx,abs(f(*vals)))
print('max |det-2D| over 2000 random real points (40 digits):',mx)
# special cases
m=sp.symbols('m',integer=True)
D01=D.subs({t[0]:0,t[1]:1,t[2]:m,t[3]:m+1})
D02=D.subs({t[0]:0,t[1]:2,t[2]:m,t[3]:m+1})
D12=D.subs({t[0]:1,t[1]:2,t[2]:m,t[3]:m+1})
c01=2*(sp.sin(m*x0)**2*sp.sin(g)**2-sp.sin(x0)**2*sp.sin(m*g)**2)
Phi=sp.sin((m+1)*x0)*sp.sin((m-2)*x0)*sp.sin(2*g)*sp.sin(g)-sp.sin(2*x0)*sp.sin(x0)*sp.sin((m+1)*g)*sp.sin((m-2)*g)
def z(e): return sp.simplify(sp.expand(sp.expand_trig(sp.trigsimp(sp.fu(e)))))
for name,e in [('D01-claim',D01-c01),('D02-2Phi',D02-2*Phi),('D12-D01(m-1)',D12-D01.subs(m,m-1))]:
    fe=sp.lambdify((g,x0,m),e,'mpmath')
    mx=max(abs(fe(mpmath.mpf(random.uniform(-3,3)),mpmath.mpf(random.uniform(-3,3)),mpmath.mpf(random.uniform(-9,9)))) for _ in range(2000))
    print(name,'max abs over 2000 random real (g,x0,m):',mx)
