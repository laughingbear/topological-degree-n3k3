# Analysis of my control hits (maps with S=2b at even distance, even V): exactness, sign of deg, C2 structure, half-space status,
# and (for the open case) the link degree of the common neighbour M at distance 2.
import json, glob, collections, numpy as np
from core import *
from t_patterns import pattern, is_halfspace
st=collections.Counter(); rng=np.random.default_rng(3)
for fn in sorted(glob.glob('out/search_V*_gen_s*.json')):
    R=json.load(open(fn))
    for h in R['hits']:
        V=h['V']; b=h['b']; x,y=h['pair']; d=cdist(x,y,V); C=np.array(h['C_int'],float); tr=h['exact_triple_deg']
        st[f"V={V} dist={d}: exact (w_x,w_y,w_xy)={tuple(tr[:3])}"]+=1
        st[f"V={V} dist={d}: sign(deg) = {np.sign(tr[3])} (authors' climbs only score S*sign(deg))"]+=1
        st[f"V={V} dist={d}: half-space pair: {is_halfspace(C,(x,y))}"]+=1
        Cx=C.copy(); Cx[x]*=-1; Cy=C.copy(); Cy[y]*=-1
        py,pyx,px,pxy=pattern(C,y,rng)[0],pattern(Cx,y,rng)[0],pattern(C,x,rng)[0],pattern(Cy,x,rng)[0]
        def gap(p,v):
            for i in range(len(p)-1):
                if p[i]=='.' and p[i+1]=='.': return (v+2+i+1)%V
            return (v+2)%V if p[0]=='.' else (v-2)%V
        ok=all(p.count('+')==b and '-' not in p and '++' not in p for p in (py,pyx,px,pxy))
        st[f"V={V} dist={d}: all four patterns extremal (b isolated '+'): {ok}"]+=1
        if ok: st[f"V={V} dist={d}: gap vertex at y (C, C^x) == x: {gap(py,y)==x and gap(pyx,y)==x}; at x (C, C^y) == y: {gap(px,x)==y and gap(pxy,x)==y}"]+=1
        if d==2:
            M=(x+y)//2 if abs(x-y)==2 else (max(x,y)+1)%V
            E=Ev(C,rng=rng); st[f"V={V} dist=2: w_M = {E.w([M])} (b={b}), w_xM={E.w([x,M])}, w_yM={E.w([y,M])}"]+=1
for k,v in sorted(st.items()): print(f"{v:5d}  {k}")
