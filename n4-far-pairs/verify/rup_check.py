# rup_check.py -- a small, solver-free checker for DRUP proofs (RUP lemmas, optional 'd' deletion lines), forward mode.
# usage: python3 -I rup_check.py formula.cnf proof.drup        (either file may be gzipped)
# Every lemma must be derivable by unit propagation from the formula plus all earlier lemmas, and the proof must contain the empty
# clause (or the final clause set must propagate to a conflict). Deletion lines are ignored: keeping more clauses can only make
# propagation stronger, and every kept clause is implied by the formula, so this is sound (it is also what makes the check
# independent of how a tool treats deleted unit clauses). Prints VERIFIED or FAILED. Not drat-trim: no RAT steps, no trimming.
import sys, gzip
def lines(p):
    f = gzip.open(p, 'rt') if p.endswith('.gz') else open(p)
    for l in f:
        l = l.strip()
        if l and l[0] not in 'cp%': yield l
def parse(p):
    buf = []
    for l in lines(p):
        for t in l.split():
            if t == 'd': buf.append('d'); continue
            x = int(t)
            if x == 0: yield buf; buf = []
            else: buf.append(x)
class DB:
    def __init__(s): s.cl = []; s.watch = {}; s.alive = []; s.units = []; s.key = {}
    def add(s, c):
        c = list(dict.fromkeys(c))
        if any(-l in c for l in c): return            # tautology
        i = len(s.cl); s.cl.append(c); s.alive.append(True); s.key.setdefault(tuple(sorted(c)), []).append(i)
        if len(c) == 1: s.units.append(i)
        for l in c[:2]: s.watch.setdefault(l, []).append(i)
    def delete(s, c):
        ids = s.key.get(tuple(sorted(dict.fromkeys(c))))
        if ids:
            i = ids.pop(); s.alive[i] = False
    def propagate(s, assume):
        val = {}
        def setl(l):
            if val.get(-l): return False
            val[l] = True; return True
        stack = []
        for l in assume:
            if val.get(-l): return True
            if not val.get(l): val[l] = True; stack.append(l)
        for i in s.units:
            if not s.alive[i]: continue
            l = s.cl[i][0]
            if val.get(-l): return True
            if not val.get(l): val[l] = True; stack.append(l)
        while stack:
            l = stack.pop(); W = s.watch.get(-l, [])
            k = 0
            while k < len(W):
                i = W[k]
                if not s.alive[i]: k += 1; continue
                c = s.cl[i]
                if c[0] == -l: c[0], c[1] = c[1], c[0]
                if val.get(c[0]): k += 1; continue
                moved = False
                for m in range(2, len(c)):
                    if not val.get(-c[m]):
                        c[1], c[m] = c[m], c[1]; s.watch.setdefault(c[1], []).append(i); W[k] = W[-1]; W.pop(); moved = True; break
                if moved: continue
                if val.get(-c[0]): return True                # conflict
                val[c[0]] = True; stack.append(c[0]); k += 1
        return False
def main(cnf, prf):
    D = DB()
    for c in parse(cnf): D.add(c)
    n = 0; empty = False
    for c in parse(prf):
        if c and c[0] == 'd': continue
        n += 1
        if not D.propagate([-l for l in c]): print(f'FAILED at lemma {n}: {c[:12]}'); return 1
        if not c: empty = True; break
        D.add(c)
    if not empty:
        if not D.propagate([]): print(f'FAILED: no empty clause derived ({n} lemmas)'); return 1
    print(f'VERIFIED: {n} lemmas, empty clause derived'); return 0
if __name__ == '__main__': sys.exit(main(sys.argv[1], sys.argv[2]))
