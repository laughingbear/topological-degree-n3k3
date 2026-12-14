"""item1_cex.py (OWN): the (FB), (DEG) and N = 9 C_max counterexamples.
For each mask: 3-term GP, crossing pairs, arc degrees, a_L, a_R, exact LP Phi (rational primal point + dual bound),
exact free point (eta = iota on every crossing set, rational, checked on every row), band LPs l_L, l_R, and the
integer vectors (data/p435_vectors.jsonl and the addendum vectors) -> mask by exact integer determinants."""
import sys, os, json, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from rlib22 import *

D = os.path.join(H, '..', 'data')
CEX = [  # (label, N, mask, claimed U, claimed (a_L, a_R) or degrees)
    ('FB  N=11 #1', 11, 0x152ada56cb51aca6954ae556ab5149a572b512b0aa, 15, (9, 9), None),
    ('FB  N=11 #2', 11, 0xad4aab554ae5355aab51aa556ae554a8aa3371118, 18, (9, 9), None),
    ('FB  N=12', 12, 0x5694ab4b5269a2aa45f42e966fa0bd1699f42e951b1b174951cb91c, 18, (10, 10), None),
    ('FB  N=13', 13, 0x34addb6a15d4529525292bd4575a95acdb19c537544e62aaaab2bcd58c1d55daa93ab6c6, 21, (11, 11), None),
    ('DEG1 i=1 N=7', 7, 0x34ae306e2, 5, (5, 3), [2, 3, 0, 2, 1, 2]),
    ('DEG2 N=7', 7, 0x2873e308a, 6, None, [3, 1, 2, 2, 0, 4]),
    ('DEG1 i=2 N=8', 8, 0x6b3599d4caccda, 7, None, [2, 2, 4, 0, 2, 1, 3]),
    ('Cmax N=9 a', 9, 0x2b416ac5a4a9b4ac346ea, 11, None, None),
    ('Cmax N=9 b', 9, 0x2b4968c5b4a9b6ac346ea, None, None, None),
    ('Cmax N=9 c', 9, 0x2b536ac5a4a9b6ac346ea, None, None, None),
    ('Cmax N=9 d', 9, 0x2b5168c5b4a996ac346ea, None, None, None),
]
VEC = {}
for line in open(os.path.join(D, 'p435_vectors.jsonl')):
    r = json.loads(line); VEC[int(r['mask'], 16)] = ('p435 ' + r['mask'][:14], r['int_vectors'])
VEC[0x2b416ac5a4a9b4ac346ea] = ('addendum (P436)', [[96, -635, -766], [102, 798, 594], [180, -770, -613], [-537, 255, 804], [449, 380, 809],
                               [-335, 774, 537], [-82, 387, 919], [-86, 992, -90], [-79, -956, -284]])

out = []
for lab, N, m, Uc, ac, degc in CEX:
    t0 = time.time(); n = N - 1
    ch = mask_to_chi(N, m); gp = gp_ok(N, ch); C = Chiro(N, ch)
    deg = C.arcdeg(); aL = len(C.band('L')); aR = len(C.band('R'))
    r = lp(C)
    fr, eta = free_test(C)
    # the free point: check eta = iota on crossing sets and eta in Q exactly (lp/free_test already checked rows)
    if fr:
        assert all(eta[S] == C.iota[S] for S in C.iota)
        assert check_point(C.rows(), sorted(eta), [eta[S] for S in sorted(eta)])
    lL = band_lp(C, 'L'); lR = band_lp(C, 'R')
    rec = dict(label=lab, N=N, mask=hex(m), gp=gp, U=C.U, B=Bn(n), aL=aL, aR=aR, deg=deg,
               Phi=str(r['val']), Phi_exact=r['exact'], Phi_lo=str(r['lo']), Phi_up=str(r['up']), free=fr,
               lL=str(lL['val']), lR=str(lR['val']), lL_exact=lL['exact'], lR_exact=lR['exact'],
               eta_denoms=sorted({v.denominator for v in eta.values()}) if fr else None,
               eta_values=sorted({str(v) for v in eta.values()}) if fr else None)
    # claims
    rec['U_claim_ok'] = (Uc is None or Uc == C.U)
    rec['a_claim_ok'] = (ac is None or ac == (aL, aR))
    rec['deg_claim_ok'] = (degc is None or degc == deg)
    if m in VEC:
        src, G = VEC[m]; chv, z = vectors_to_chi(G)
        mv = chi_to_mask(N, chv)
        rec['vectors'] = src; rec['vec_zero_det'] = z; rec['vec_mask_equal'] = (mv == m)
        rec['vec_bits_diff'] = bin(mv ^ m).count('1')
    else:
        rec['vectors'] = None
    if lab.startswith('Cmax'):
        rec['Cmax_L'] = str(r['val'] + lL['val']) + ' vs B(n)+n-2 = ' + str(Bn(n) + n - 2)
        rec['Cmax_R'] = str(r['val'] + lR['val']) + ' vs ' + str(Bn(n) + n - 2)
    rec['sec'] = round(time.time() - t0, 1)
    out.append(rec); print(json.dumps(rec), flush=True)

print('\nSUMMARY')
for r in out:
    print('%-14s N=%2d GP=%s U=%s B=%s aL,aR=%s,%s Phi=%s exact=%s free=%s lL,lR=%s,%s vectors=%s claims(U,a,deg)=%s,%s,%s' % (
        r['label'], r['N'], r['gp'], r['U'], r['B'], r['aL'], r['aR'], r['Phi'], r['Phi_exact'], r['free'], r['lL'], r['lR'],
        (r['vec_mask_equal'], r['vec_zero_det']) if r['vectors'] else None, r['U_claim_ok'], r['a_claim_ok'], r['deg_claim_ok']))
