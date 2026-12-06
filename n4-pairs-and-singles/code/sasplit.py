# Where does SA's second unit live?  Maxima (OBJ units, OBJ = 8 x per-ordering average) of the z-part alone, the P-part alone, and P-part per row.
import hyb
from xmix import Enc, win
def part(V,z,P,which):
    E=Enc(V); Wz=win((z,),V); WP=win(P,V); lits=[]; const=0
    for zfirst in (True,False):
        Nz=() if zfirst else tuple(sorted(P)); NP=(z,) if zfirst else ()
        if 'z' in which: l,c=hyb.single_row(E,z,WP,Nz,2); lits+=l; const+=c
        if 'P' in which: l,c=hyb.pair_rows(E,P,Wz,NP,2); lits+=l; const+=c
    return hyb.maximize(E,lits,const)
V=21
for w in ('z','P','zP'):
    m=part(V,0,(9,10),w); print(w,'max OBJ',m,'per ordering',m/8,flush=True)
