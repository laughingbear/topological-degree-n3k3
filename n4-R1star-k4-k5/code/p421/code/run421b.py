"""run421b.py -- P421: loaders for the stored paths (kill, samples, games, violators) and a light analysis (no census)."""
import json, re, os, itertools, collections
from fractions import Fraction as Fr
import lib18, lib421

UP = '/mnt/user-data/uploads/math-lab/referee-batch18/referee-batch18-2026-12-12'

def _fr(x):
    return Fr(float.fromhex(x)) if isinstance(x, str) and 'x' in x else Fr(x)

def load_all():
    """list of (tag, N, chirotope string)."""
    out = []
    for i, d in enumerate(json.load(open(UP + '/inputs/kill416_candidates.json'))):
        g = [tuple(int(x) for x in v) for v in d['g']]; out.append(('kill%d' % i, len(g), lib18.chi_to_string(len(g), lib18.chi_from_points(g))))
    for f in ('samples408_k4', 'samples407_k4', 'samples408_k5', 'samples407_k5', 'samples408_k6'):
        for i, d in enumerate(json.load(open(UP + '/inputs/samples/' + f + '.json'))):
            g = [tuple(_fr(x) for x in v) for v in d['g']]; out.append(('%s#%d' % (f, i), len(g), lib18.chi_to_string(len(g), lib18.chi_from_points(g))))
    for name, fn in (('K6', 'kill398_k6.json'), ('game2k7', 'g2cert_k7.json'), ('game2k8', 'g2cert_k8.json'), ('s911', 'g1cert_s911.json'), ('s913', 'g1cert_s913.json')):
        d = json.load(open(UP + '/inputs/' + fn)); d = d['certs'][0] if 'certs' in d else d
        g = [tuple(Fr(x) for x in p) for p in d['g']]; out.append((name, len(g), lib18.chi_to_string(len(g), lib18.chi_from_points(g))))
    txt = open(UP + '/inputs/p417out/Rend_violators417.log').read()
    for m in re.finditer(r'R-end violator N (\d+):.*?chi = ([+-]+)', txt, re.S):
        out.append(('Rend_viol_N%s' % m.group(1), int(m.group(1)), m.group(2)))
    m = re.search(r'realise_chi417.py (\d+) ([+-]+) S', open(UP + '/inputs/p417out/realise_Sviolator.log').read())
    out.append(('S_viol_N10', int(m.group(1)), m.group(2)))
    return out

def light(a):
    """(tag, N, s, with_minors) -> dict: U, need, nu, nu_A, nu_grid, nustar, end-minor data."""
    tag, N, s, with_minors = a
    st = lib18.Struct(N, lib18.chi_from_string(N, s)); n = st.n; g = lib421.G(st); need = lib421.need_of(st.U, n)
    nu, ch = lib421.max_packing(st, g.gad)
    grid = [x for x in g.gad if g.is_grid(x)]; Aonly = [x for x in g.gad if x['type'] == 'A']
    out = dict(tag=tag, N=N, U=st.U, B=lib421.B(n), need=need, nu=nu, nA=g.nA, nB=g.nB, nu_grid=lib421.max_packing(st, grid)[0],
               nu_A=lib421.max_packing(st, Aonly)[0])
    lo, ub = lib421.frac_packing(st, g.gad); out['nustar'] = (str(lo), str(ub))
    if with_minors:
        for t, drop in (('e0', (0,)), ('en', (n,)), ('e01', (0, 1)), ('enn', (n - 1, n))):
            out['a_' + t] = sum(1 for p in st.crossing if set(st.sets[p]) & set(drop)); out['nu_' + t] = lib421.nu_of(lib421.minor(st, drop))
    return out

def I_flags(r, n):
    """(I1 exists-end, I1 both ends, I2 exists-end, I2 both) from an analyse/light record."""
    c1 = -(-(n - 2) // 2); c2 = n - 2
    f = lambda a, c: max(0, -(-(a - c) // 2))
    i1 = [r['nu'] - r['nu_e0'] >= f(r['a_e0'], c1), r['nu'] - r['nu_en'] >= f(r['a_en'], c1)]
    i2 = [r['nu'] - r['nu_e01'] >= f(r['a_e01'], c2), r['nu'] - r['nu_enn'] >= f(r['a_enn'], c2)]
    return any(i1), all(i1), any(i2), all(i2)

def light_lp(a):
    r = light(a); tag, N, s, wm = a
    st = lib18.Struct(N, lib18.chi_from_string(N, s)); d = lib18.lp_value_exact(st)
    r['lp_bound'] = str(d['bound']); r['lp_primal'] = str(d['primal']); return r

def light_lp2(a):
    r = light(a); tag, N, s, wm = a
    st = lib18.Struct(N, lib18.chi_from_string(N, s))
    if st.P == 0: r['lp_bound'] = '0'; r['lp_primal'] = '0'; return r
    d = lib18.lp_value_exact(st); r['lp_bound'] = str(d['bound']); r['lp_primal'] = str(d['primal']); return r
