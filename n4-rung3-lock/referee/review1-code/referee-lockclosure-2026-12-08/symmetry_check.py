# Reversal symmetry Phi = -chi o pi of F6 (pi reverses the column labels, fixes 0..7): checks on the package's data.
#   mirror start(a)   == bitwise complement of forward start(~a)   (as state sets)
#   mirror closure(a) == bitwise complement of forward closure(~a) (as state sets)
#   rounds mirror(a)  == rounds forward(~a) where the forward rounds are recorded
# python3 symmetry_check.py PKGDIR
import sys, os, json, pickle, glob
P = sys.argv[1]
def comp_s(S): return {tuple(1 - x for x in st) for st in S}
def comp_a(a): return tuple(1 - x for x in a)
by = pickle.load(open(os.path.join(P, 'p287g_start.pkl'), 'rb')); mb = pickle.load(open(os.path.join(P, 'p287g_mstart.pkl'), 'rb'))
print("start totals:", sum(map(len, by.values())), sum(map(len, mb.values())))
print("mstart(a) == complement(start(~a)) for all 64:", all(mb[a] == comp_s(by[comp_a(a)]) for a in mb))
ok = 0
for a in mb:
    s = ''.join(map(str, a)); c = ''.join(map(str, comp_a(a)))
    M = set(pickle.load(open(os.path.join(P, f'p287g_mclosure_{s}.pkl'), 'rb'))); F = set(pickle.load(open(os.path.join(P, f'p287g_closure_{c}.pkl'), 'rb')))
    ok += (M == comp_s(F))
print("mclosure(a) == complement(closure(~a)) as sets:", ok, "/ 64")
v = json.load(open(os.path.join(P, 'p287g_VERIFY.json'))); m = json.load(open(os.path.join(P, 'p287g_MIRROR.json')))
print("sizes: mirror(a) == forward(~a) for all 64:", all(m[k]['closure'] == v[str(comp_a(eval(k)))]['closure'] for k in m))
r = {}
for f in glob.glob(os.path.join(P, 'p287g_close_*.json')) + glob.glob(os.path.join(P, 'closures', 'p287g_close_*.json')) + [os.path.join(P, 'p287g_RESULTS.json')]:
    if os.path.exists(f): r.update(json.load(open(f)))
print(f"forward rounds recorded for {len(r)} vectors, max {max(x['rounds'] for x in r.values())}; mirror rounds max {max(x['rounds'] for x in m.values())}")
print("rounds mirror(~a) == rounds forward(a) on the recorded vectors:", all(m[str(comp_a(eval(k)))]['rounds'] == r[k]['rounds'] for k in r))
