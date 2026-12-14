"""tier421.py -- P421 PH4: certify (E_LP) on every chirotope whose crossing table has no sufficient block packing.
tier (ii): exact maximum A/B gadget packing (lib421; exact certificate asserted); tier (iii): exact LP certificate (lib18)."""
import lib18, lib421

def certify(a):
    N, s = a
    st = lib18.Struct(N, lib18.chi_from_string(N, s)); n = st.n; need = lib421.need_of(st.U, n); nu = lib421.nu_of(st)
    out = dict(chi=s, U=st.U, need=need, nu=nu, bound=st.U - 2 * nu, tier='pack')
    if nu < need:
        d = lib18.lp_value_exact(st); out['tier'] = 'lp'; out['lp_bound'] = str(d['bound']); out['lp_primal'] = str(d['primal']); out['ok'] = d['bound'] <= lib421.B(n)
    else: out['ok'] = True
    return out
