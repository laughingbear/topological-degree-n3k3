# P306: minimal failed-literal proofs.  A proof = a sequence of signs l_1..l_k such that (hypotheses + l_1..l_{t-1} + not l_t) propagates to a
# conflict for each t, and (hypotheses + l_1..l_k) propagates to a conflict.  Deletion-minimised.
import sys, time
import p306_look as L
def valid(pb, seq):
    for t, l in enumerate(seq):
        if pb.up(seq[:t] + [-l])[0]: return False
    return not pb.up(seq)[0]
def collect(pb, cand):
    seq = []
    for rd in range(8):
        ok, props = pb.up(seq)
        if not ok: return seq
        known = set(abs(l) for l in props) | set(abs(l) for l in seq) | set(abs(l) for l in pb.ass); new = 0
        for v in cand:
            if v in known: continue
            for s in (1, -1):
                if not pb.up(seq + [s * v])[0]:
                    seq.append(-s * v); new += 1
                    ok2, props = pb.up(seq)
                    if not ok2: return seq
                    known |= set(abs(l) for l in props); break
        if not new: return None
    return None
def minimise(pb, seq):
    n = len(seq) - 1
    while n >= 0:
        t = seq[:n] + seq[n+1:]
        if valid(pb, t): seq = t
        n -= 1
    return seq
if __name__ == "__main__":
    R = int(sys.argv[1]); g, g2, i, i2 = map(int, sys.argv[2:6]); mode = sys.argv[6]
    notneg = [i+1, i2-1] if mode == "A" else [i-1, i2+1]; pb = L.Prob(R, g, g2, i, i2, notneg); t = time.time()
    best = None
    for cand in (pb.planar, list(pb.var.values()), list(reversed(list(pb.var.values())))):
        seq = collect(pb, cand)
        if seq is None: continue
        assert valid(pb, seq); m = minimise(pb, seq)
        if best is None or len(m) < len(best): best = m
    if best is None: print("no failed-literal proof"); sys.exit()
    print(f"R={R} (g,g')=({g},{g2}) pair ({i},{i2}) form {mode}: failed-literal proof with {len(best)} steps [{time.time()-t:.0f}s]: " + ", then ".join(pb.name(l) for l in best))
