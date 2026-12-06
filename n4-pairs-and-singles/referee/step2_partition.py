"""Item 1 (Step 2) mechanically: for many shapes with gaps >= 4,
 (a) every slot of every fan is in exactly one class of the table (own / pair-pair / SA / SS / free);
 (b) slot counts per class match Step 3's counts;
 (c) dependence: the slot value in chi^N equals the value in chi^{N restricted to partner + window owner}
     (random sign functions), and phi at window boundaries does not depend on N at all;
 (d) the end-triple slots of every pair are own slots;
 (e) exact bookkeeping identity on random chi: the ordering-average of S equals the sum of the per-term averages
     computed from the reduced states (as the proof's Step 3 adds them up), with the single rows' potentials telescoping.
"""
import itertools, numpy as np
from fractions import Fraction
import lemmam as L
from gadgets import win

def shapes():
    out = []
    for V in range(11, 24, 2):
        for k in range(0, 3):
            for m in range(0, 4):
                if 2 * k + m == 0 or 6 * k + 5 * m > V: continue
                # place pieces with gaps: first gaps exactly 4, then one larger, rotated so a window straddles 0
                pcs = []; pos = 0
                for i in range(k): pcs.append((pos, pos + 1)); pos += 2 + 4
                for i in range(m): pcs.append((pos,)); pos += 1 + 4
                if pos - 4 > V: continue
                # distribute the remaining free vertices onto the last gap (>= 4 automatically if pos - 4 + 4 <= V)
                if (V - (pos - 4)) < 4: continue
                for shift in (0, V - 1, V - 3):
                    out.append((V, tuple(tuple((c + shift) % V for c in p) for p in pcs)))
    return out

def classify(u, j, piece_of, pieces, V):
    """class of slot (u, j) of the fan of u"""
    P = piece_of[u]; cls = []
    for Q in pieces:
        if Q == P: continue
        W = set(win(Q, V))
        if j in W and (j + 1) % V in W:
            cls.append(('AA' if len(P) == 2 and len(Q) == 2 else 'SS' if len(P) == 1 and len(Q) == 1 else 'SA', Q))
    if not cls: cls.append(('own' if len(P) == 2 else 'free', None))
    return cls

def orderings(pieces):
    for po in itertools.permutations(pieces):
        for ints in itertools.product(*[list(itertools.permutations(p)) for p in po]):
            yield tuple(x for p in ints for x in p)

rng = np.random.default_rng(11); problems = 0; nshapes = 0; nslots = 0
for V, pieces in shapes():
    nshapes += 1
    U = [x for p in pieces for x in p]; k = sum(1 for p in pieces if len(p) == 2); m = len(pieces) - k; h = 2 * k + m
    piece_of = {x: p for p in pieces for x in p}
    # gaps >= 4 check
    pts = sorted(U, key=lambda x: x);
    for p in pieces:
        for q in pieces:
            if p != q and set(win(p, V)) & set(win(q, V)): problems += 1; print('windows overlap', V, pieces)
    counts = {}
    for u in U:
        for j in L.slots_of(u, V):
            cls = classify(u, j, piece_of, pieces, V); nslots += 1
            if len(cls) != 1: problems += 1; print('slot in several classes', V, pieces, u, j, cls)
            c = cls[0][0]; counts[(u, c)] = counts.get((u, c), 0) + 1
    # (b) counts
    for p in pieces:
        if len(p) == 2:
            own = sum(counts.get((u, 'own'), 0) for u in p)
            if own != 2 * (V - 4) - 10 * (k - 1) - 8 * m: problems += 1; print('own count', V, pieces, own)
            for u in p:
                if counts.get((u, 'AA'), 0) != 5 * (k - 1) or counts.get((u, 'SA'), 0) != 4 * m: problems += 1; print('cross count', V, pieces, u)
        else:
            z = p[0]
            if counts.get((z, 'free'), 0) != V - 4 - 5 * k - 4 * (m - 1): problems += 1; print('free count', V, pieces, counts)
            if counts.get((z, 'SA'), 0) != 5 * k or counts.get((z, 'SS'), 0) != 4 * (m - 1): problems += 1; print('single cross count', V, pieces)
    # (d) end triples are own
    for p in pieces:
        if len(p) == 2:
            y, x = p
            for (u, j) in ((y, y + 2), (y, y + 3), (x, y + 3), (y, y - 3), (x, y - 3), (x, y - 2)):
                if classify(u, j % V, piece_of, pieces, V)[0][0] != 'own': problems += 1; print('end triple not own', V, pieces, u, j)
    # (c) dependence, (e) identity: random chi
    for trial in range(2):
        chi = L.Chi.random(V, rng)
        ords = list(orderings(pieces)); n = len(ords)
        # true average
        avg = Fraction(sum(L.ordering_sum(chi, o) for o in ords), n)
        # reduced-state evaluation, term by term as in the proof
        total = Fraction(0)
        for u in U:
            P = piece_of[u]; partner = [v for v in P if v != u]
            for j in L.slots_of(u, V):
                c, Q = classify(u, j, piece_of, pieces, V)[0]
                allowed = set(partner) | (set(Q) if Q else set())
                # average over orderings of the slot value, computed from N and from the reduced N
                s_full = 0; s_red = 0
                for o in ords:
                    N = tuple(o[:o.index(u)]); Nr = tuple(sorted(set(N) & allowed))
                    a = L.slot(chi, u, j, N); b = L.slot(chi, u, j, Nr); s_full += a; s_red += b
                    if a != b: problems += 1; print('dependence fails', V, pieces, u, j, N)
                total += Fraction(s_full, n)
        if total != avg: problems += 1; print('identity fails', V, pieces, total, avg)
        # boundary phi independence for singles
        for p in pieces:
            if len(p) == 1:
                z = p[0]
                for q in pieces:
                    if q == p: continue
                    for v in ((q[0] - 2) % V, (max(q, key=lambda c: (c - q[0]) % V) + 2) % V):   # entry / exit vertex
                        vals = {chi.br((z - 1, z, z + 1, v), tuple(o[:o.index(z)])) for o in ords}
                        if len(vals) != 1: problems += 1; print('boundary phi depends on ordering', V, pieces, z, v)
print(f'{nshapes} shapes, {nslots} slots classified; problems = {problems}')
