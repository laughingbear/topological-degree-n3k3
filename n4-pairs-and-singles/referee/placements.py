"""Gadget values at many placements (pattern level), V = 11..27, incl. windows straddling the label-0 edge and the pair on
either side of the single; plus the 'abstract' 11-point (SA) / 10-point (SS) instance: only the cyclic order matters."""
import itertools, time
from gadgets import gadget_SA, gadget_SS, max_milp, max_brute_SS, win

def ok_gap(pieces, V):
    pts = sorted(set(itertools.chain(*pieces)))
    # every cyclic gap between consecutive pieces >= 4 (pieces are singles or adjacent pairs)
    pcs = sorted(pieces, key=lambda p: p[0])
    for a, b in zip(pcs, pcs[1:] + [pcs[0]]):
        last = max(a, key=lambda v: (v - a[0]) % V); first = b[0]
        if (first - last - 1) % V < 4: return False
    return True

t0 = time.time(); vals_SA = set(); vals_SS = set(); nSA = nSS = 0
for V in range(11, 28, 2):
    for z in range(V):
        for y in range(V):
            P = (y, (y + 1) % V)
            if z in P or not ok_gap([(z,), P], V): continue
            # sample: keep ~6 placements per V spread over positions, always include wrap-around ones
            wrap = (0 in win((z,), V) and V - 1 in win((z,), V)) or (0 in win(P, V) and V - 1 in win(P, V))
            if not wrap and (z * 7 + y) % max(1, V // 2) != 0: continue
            v = max_milp(gadget_SA(V, z, P), V); vals_SA.add(v); nSA += 1
            if v != 36: print('SA DIFFERS', V, z, P, v)
    for z in range(V):
        for z2 in range(z + 1, V):
            if not ok_gap([(z,), (z2,)], V): continue
            wrap = (0 in win((z,), V) and V - 1 in win((z,), V)) or (0 in win((z2,), V) and V - 1 in win((z2,), V))
            if not wrap and (z * 5 + z2) % max(1, V // 2) != 0: continue
            v = max_milp(gadget_SS(V, z, z2), V); vals_SS.add(v); nSS += 1
            if v != 12: print('SS DIFFERS', V, z, z2, v)
print(f'SA: {nSA} placements, values (x8 per-ordering) {sorted(vals_SA)};  SS: {nSS} placements, values (x4) {sorted(vals_SS)}  ({time.time()-t0:.0f}s)')
# abstract instances: V = 11 (SA: gaps exactly 4 on both sides, all 11 points are window points) and V = 10 is even but the
# gadget does not know V: SS on 10 points with both gaps = 2 free vertices... windows must be disjoint: z=0, z2=5 at V=10.
print('SA at V=11, z=0, P=(5,6) (every point is a window point):', max_milp(gadget_SA(11, 0, (5, 6)), 11))
print('SS at V=10, z=0, z2=5 (every point is a window point):', max_brute_SS(10, 0, 5)[0])
