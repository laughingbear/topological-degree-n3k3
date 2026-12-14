
"""wrapper for bb417 with an independent verification of every YES witness (core17 cells and forms, integers)."""
import subprocess, os, sys, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'ref17'))
from core17 import Chi, crossing, all_cells, changes
def chi_from_str(N, s):
    TR = list(itertools.combinations(range(N), 3)); return Chi(N, {t: (1 if s[q] == '+' else -1) for q, t in enumerate(TR)})
def forms2(C, H):
    N = C.N; full = list(range(N)); Fs = []
    for l in range(N - 1):
        Hm, _ = crossing(C, full[:l] + full[l + 2:]); D = dict(H)
        for S, io in Hm.items(): D[S] = D.get(S, 0) - io
        Fs.append({S: v for S, v in D.items() if v != 0})
    return Fs
def bb(N, s, mode, t, cap=200000000):
    r = subprocess.run([os.path.join(HERE, 'bb417'), mode, str(t), str(cap)], input='%d\n%s\n' % (N, s), capture_output=True, text=True)
    tk = r.stdout.split()
    if tk[0] != 'YES': return tk[0], None, int(tk[tk.index('nodes') + 1])
    w = r.stdout.splitlines()[0][4:]            # may be empty (no positive 4-set)
    C = chi_from_str(N, s); pos = sorted(C.positive()); H, _ = crossing(C); eta = {S: (1 if c == '+' else -1) for S, c in zip(pos, w)}
    assert len(w) == len(pos)
    assert all(changes([eta[S] for S in c]) <= 2 for c in all_cells(C).values()), 'witness fails a cell'
    if mode == 'X': val = sum(H[S] * eta[S] for S in H)
    else:
        Fs = forms2(C, H)
        if mode == 'E': Fs = [Fs[0], Fs[-1]]
        if mode == 'S':
            D = dict(Fs[0])
            for S_, v in Fs[-1].items(): D[S_] = D.get(S_, 0) + v
            Fs = [D]
        val = min(sum(c * eta[S] for S, c in D.items()) for D in Fs)
    assert val >= t, 'witness value %d < %d' % (val, t)
    return 'YES', eta, int(tk[tk.index('nodes') + 1])
def exact(N, s, mode, guess, cap=200000000):
    """exact optimum: largest t with YES, searched around guess (step 1 for D, step 2 parity-free for X handled by scanning)"""
    t = guess; a = bb(N, s, mode, t, cap)[0]
    if a == 'CAP': return None
    if a == 'YES':
        while True:
            b = bb(N, s, mode, t + 1, cap)[0]
            if b == 'CAP': return None
            if b == 'NO': return t
            t += 1
    while True:
        t -= 1; b = bb(N, s, mode, t, cap)[0]
        if b == 'CAP': return None
        if b == 'YES': return t
