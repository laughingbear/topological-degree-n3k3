"""Sector criterion (Theorem S of REPORT-batch90).  Units: h = 2*pi/V; everything doubled (units h/2) so odd V is exact.
Edge of K with step p*h at angle phi=i*h, edge of AL with step q*h at angle psi=k*h.  In coordinate with frequency a,
the open arg-intervals meet iff  D = a*(k-i) + V/2  lies (mod V) in the open interval between -q*a and p*a."""
from math import gcd
def red(a,V):
    """representative of a mod V in (-V/2, V/2]; returns None if it equals V/2 (half great circle: inapplicable)"""
    a%=V
    if 2*a>V: a-=V
    return None if 2*a==V else a
def _meets(V,a,m,p,q,closed=False):
    # doubled units: 2D = 2a m + V, interval between -2qa and 2pa (mod 2V)
    D=(2*a*m+V)%(2*V); lo,hi=sorted((-2*q*a,2*p*a))
    for t in (D-2*V,D,D+2*V):
        if (lo<=t<=hi) if closed else (lo<t<hi): return True
    return False
def crit(V,a,b,kind,closed=False):
    """kind 'x': K=P, L=P (p=q=1, all m).  'x2': K=P, L=H or Q (p=1,q=2, all m).  'sig': K=L=H (p=q=2, m even).
    Returns (applicable, passes).  Needs p|a|,q|a|,p|b|,q|b| < V/2 (sectors narrower than pi)."""
    p,q,ms={'x':(1,1,range(V)),'x2':(1,2,range(V)),'sig':(2,2,range(0,V,2))}[kind]
    w=max(p,q)
    if 2*w*abs(a)>=V or 2*w*abs(b)>=V: return (False,None)
    for m in ms:
        if (_meets(V,a,m,p,q,closed) if a else False) and (_meets(V,b,m,p,q,closed) if b else False): return (True,False)
    return (True,True)
def v2(n):
    n=abs(n); k=0
    if n==0: return 99
    while n%2==0: n//=2; k+=1
    return k
