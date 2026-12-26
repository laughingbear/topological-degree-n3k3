import json, os
from itertools import permutations
res = {}
for p in (0, 1):
    if os.path.exists("orders_%d.json" % p):
        for k, v in json.load(open("orders_%d.json" % p)).items():
            if v[1] is not None: res[k] = v[1]
    if os.path.exists("orders2_%d.json" % p):
        for k, v in json.load(open("orders2_%d.json" % p)).items(): res[k] = v
for p in (0, 1):
    if os.path.exists("orders3_%d.json" % p):
        for k, v in json.load(open("orders3_%d.json" % p)).items(): res[k] = v
full = {}
for k, v in res.items(): full[k] = v; full[k[::-1]] = v          # time reversal
sat = sorted(k for k in full if full[k] == "sat"); uns = sorted(k for k in full if full[k] == "unsat"); unk = sorted(k for k in full if full[k] not in ("sat", "unsat"))
print("orders run directly: %d of 360 (one of each reversed pair); with time reversal: decided %d of 720: SAT %d, UNSAT %d, unknown/timeout %d, not reached %d" % (len(res), len(sat)+len(uns), len(sat), len(uns), len(unk), 720-len(full)))
show = lambda k: "".join(str(int(c)+1) for c in k)
pos = lambda k: {int(c): i for i, c in enumerate(k)}
def P0(k):   # t1<t2<t3<t4, t4<t5, t4<t6 (members 0-based)
    p = pos(k); return p[0] < p[1] < p[2] < p[3] and p[3] < p[4] and p[3] < p[5]
ex = [k for k in uns if P0(k) or P0(k[::-1])]
print("UNSAT orders explained by my chain (t1<t2<t3<t4<t5,t6) or its time reverse: %d; UNSAT for another reason: %d" % (len(ex), len(uns)-len(ex)))
print("any SAT order with the chain pattern (must be 0):", sum(P0(k) or P0(k[::-1]) for k in sat))
# simple necessary pairs: for which pairs (i,j) is 'i before j' present in every SAT order
print("UNSAT orders (member numbers in order of time):", " ".join(show(k) for k in uns))
print("SAT orders:", " ".join(show(k) for k in sat))
print("not decided:", " ".join(show(k) for k in permutations("012345") if "".join(k) not in full) [:2000])
