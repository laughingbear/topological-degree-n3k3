"""Own forward RUP checker (python, two watched literals).  Input: CNF (list of int lists) and a DRUP proof as
produced by MiniSat/Glucose through python-sat (lines 'l1 l2 ... 0', deletions 'd ...' are ignored, which is sound:
keeping clauses can only help unit propagation, and every kept clause is implied by the formula).
check(cnf, proof) returns (True, n_lemmas) iff every lemma is RUP w.r.t. the clauses before it and the final clause
database is refuted by unit propagation (i.e. the empty clause is RUP)."""


class Checker:
    def __init__(self, nv):
        self.val = [0] * (nv + 1)          # 0 unassigned, 1 true, -1 false (index = var)
        self.watch = {}                    # literal -> list of clause indices watching it
        self.cls = []
        self.trail = []
        self.conflict0 = False             # conflict at level 0

    def value(self, l):
        v = self.val[abs(l)]
        return v if l > 0 else -v

    def _assign(self, l):
        self.val[abs(l)] = 1 if l > 0 else -1
        self.trail.append(l)

    def _propagate(self, start):
        """propagate trail from position start; returns True on conflict"""
        q = start
        while q < len(self.trail):
            l = self.trail[q]; q += 1
            fl = -l
            ws = self.watch.get(fl)
            if not ws:
                continue
            new = []
            i = 0
            n = len(ws)
            conflict = False
            while i < n:
                ci = ws[i]; i += 1
                c = self.cls[ci]
                if c[0] == fl:
                    c[0], c[1] = c[1], c[0]
                # now c[1] == fl
                if self.value(c[0]) == 1:
                    new.append(ci); continue
                found = False
                for k in range(2, len(c)):
                    if self.value(c[k]) != -1:
                        c[1], c[k] = c[k], c[1]
                        self.watch.setdefault(c[1], []).append(ci)
                        found = True
                        break
                if found:
                    continue
                new.append(ci)
                if self.value(c[0]) == -1:
                    conflict = True
                    new.extend(ws[i:])
                    break
                self._assign(c[0])
            self.watch[fl] = new
            if conflict:
                return True
        return False

    def add(self, clause):
        """add clause permanently (level 0)"""
        if self.conflict0:
            return
        c = list(dict.fromkeys(clause))
        if any(-l in c for l in c):
            return
        # order: non-false literals first
        c.sort(key=lambda l: self.value(l) == -1)
        if len(c) == 0 or self.value(c[0]) == -1:
            self.conflict0 = True; return
        if len(c) == 1 or self.value(c[1]) == -1:
            if self.value(c[0]) == 0:
                st = len(self.trail)
                self._assign(c[0])
                if self._propagate(st):
                    self.conflict0 = True
            if len(c) == 1:
                return
        ci = len(self.cls)
        self.cls.append(c)
        self.watch.setdefault(c[0], []).append(ci)
        self.watch.setdefault(c[1], []).append(ci)

    def is_rup(self, clause):
        if self.conflict0:
            return True
        st = len(self.trail)
        conflict = False
        for l in clause:
            v = self.value(l)
            if v == 1:
                conflict = True; break
            if v == 0:
                self._assign(-l)
        if not conflict:
            conflict = self._propagate(st)
        for l in self.trail[st:]:
            self.val[abs(l)] = 0
        del self.trail[st:]
        return conflict


def check(cnf, nv, proof):
    ck = Checker(nv)
    for c in cnf:
        ck.add(c)
    n = 0
    for line in proof:
        line = line.strip()
        if not line or line.startswith('d'):
            continue
        lits = [int(x) for x in line.split()]
        assert lits[-1] == 0
        lits = lits[:-1]
        if not ck.is_rup(lits):
            return False, n
        ck.add(lits)
        n += 1
        if ck.conflict0:
            break
    return (ck.conflict0 or ck.is_rup([])), n
