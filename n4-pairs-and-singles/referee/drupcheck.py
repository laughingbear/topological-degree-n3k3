"""Referee's own forward DRUP checker (two watched literals, deletions honoured), independent of pysat and of the bundle.
Usage: python3 drupcheck.py file.cnf file.drup
Each lemma must be RUP w.r.t. the current clause database (original clauses + earlier lemmas - deleted clauses);
the proof must end with (or derive) the empty clause."""
import sys, time
from collections import defaultdict

def load_cnf(fn):
    cl = []; nv = 0
    for line in open(fn):
        if line.startswith(('p', 'c')) or not line.strip(): continue
        lits = [int(t) for t in line.split()]; assert lits[-1] == 0
        cl.append(lits[:-1]); nv = max([nv] + [abs(l) for l in lits[:-1]])
    return nv, cl

class DB:
    def __init__(self, nv):
        self.watch = defaultdict(list)     # literal -> list of clause ids watching it
        self.clauses = {}                  # id -> list
        self.units = {}                    # id -> literal (unit clauses)
        self.nid = 0
        self.bykey = defaultdict(list)     # sorted tuple -> ids (for deletions)
        self.val = {}                      # literal -> True/False (both polarities stored)
        self.trail = []
    def add(self, c):
        self.nid += 1; cid = self.nid
        c = list(dict.fromkeys(c))         # dedupe literals
        self.clauses[cid] = c; self.bykey[tuple(sorted(c))].append(cid)
        if len(c) == 1: self.units[cid] = c[0]
        elif len(c) >= 2:
            self.watch[c[0]].append(cid); self.watch[c[1]].append(cid)
        return cid
    def delete(self, c):
        key = tuple(sorted(dict.fromkeys(c)))
        ids = self.bykey.get(key)
        if not ids: return False
        cid = ids.pop(); cc = self.clauses.pop(cid)
        if cid in self.units: del self.units[cid]
        else:
            for w in cc[:2]:
                if cid in self.watch[w]: self.watch[w].remove(cid)
        return True
    def assign(self, l):
        self.val[l] = True; self.val[-l] = False; self.trail.append(l)
    def undo(self):
        for l in self.trail: del self.val[l]; del self.val[-l]
        self.trail = []
    def propagate(self, assumptions):
        """assign the assumptions (+ all unit clauses), propagate; return True iff conflict.
        On return the trail is undone, but self.val is left holding the final assignment copy for inspection."""
        self.undo()
        queue = []
        for l in list(self.units.values()) + list(assumptions):
            v = self.val.get(l)
            if v is False: self.undo(); return True
            if v is None: self.assign(l); queue.append(l)
        qi = 0
        while qi < len(queue):
            l = queue[qi]; qi += 1
            fl = -l                                       # literal that became false
            wl = self.watch[fl]; i = 0
            while i < len(wl):
                cid = wl[i]; c = self.clauses[cid]
                if c[0] == fl: c[0], c[1] = c[1], c[0]
                other = c[0]
                if self.val.get(other) is True: i += 1; continue
                found = False
                for k in range(2, len(c)):
                    if self.val.get(c[k]) is not False:
                        c[1], c[k] = c[k], c[1]; self.watch[c[1]].append(cid); wl[i] = wl[-1]; wl.pop(); found = True; break
                if found: continue
                if self.val.get(other) is False: self.lastval = {}; self.undo(); return True     # conflict
                self.assign(other); queue.append(other); i += 1
        self.lastval = dict(self.val); self.undo(); return False

def check(cnf, drup, verbose=True, deletions='unit-safe'):
    """deletions: 'honour' | 'ignore' | 'unit-safe' (drat-trim's default: ignore a deletion of a clause that is unit
    under the root-level unit propagation, which MiniSat-family solvers emit without logging the unit)"""
    nv, cl = load_cnf(cnf); db = DB(nv)
    for c in cl: db.add(c)
    t = time.time(); n = 0; ndel = 0; nunitdel = 0; empty = False
    for line in open(drup):
        s = line.split()
        if not s: continue
        if s[0] == 'd':
            lits = [int(x) for x in s[1:-1]]
            if deletions == 'ignore': continue
            if deletions == 'unit-safe':
                db.propagate([]); root = db.lastval           # root-level assignment (val is cleared by undo)
                nonfalse = [l for l in lits if root.get(l) is not False]
                if len(nonfalse) <= 1:                      # unit (possibly the reason of a root unit) or conflicting: keep it
                    nunitdel += 1; continue
            ndel += 1
            if not db.delete(lits):
                if verbose: print('  warning: deleted clause not found', lits[:6])
            continue
        lits = [int(x) for x in s[:-1]]; n += 1
        if not db.propagate([-l for l in lits]):
            return False, f'lemma {n} is NOT RUP: {lits[:8]}...'
        if not lits: empty = True; break
        db.add(lits)
    if not empty:
        empty = db.propagate([])
    return empty, f'{n} lemmas, {ndel} deletions applied, {nunitdel} unit deletions ignored, all RUP, empty clause derived: {empty} ({time.time()-t:.1f}s)'

if __name__ == '__main__':
    mode = sys.argv[3] if len(sys.argv) > 3 else 'unit-safe'
    ok, msg = check(sys.argv[1], sys.argv[2], deletions=mode); print(('VERIFIED ' if ok else 'FAILED ') + f'[deletions: {mode}] ' + msg)
