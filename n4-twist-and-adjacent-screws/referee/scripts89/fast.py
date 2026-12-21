import ctypes,os
_L=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'fastlk.so'))
LL=ctypes.c_longlong
def _arr(G):
    flat=[c for v in G for c in v]; return (LL*len(flat))(*flat)
def quant(G):
    out=(ctypes.c_int*5)(); r=_L.quant(_arr(G),len(G),out)
    return None if r else tuple(out)
def minors_ok(G): return bool(_L.minors_ok(_arr(G),len(G)))
