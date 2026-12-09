# P303: written chains for steps (a) and (b) (pure unit propagation after assuming the NEGATION of the goal sign; own propagator)
import sys
import p302_patterns as P, p303_farpair as F, p303_up as U
def chain(R, order, i, step):
    A, B = P.checker(R); first, second = (A, B) if order == "AB" else (B, A); c0 = R + 2; c2, c3 = c0 + 2, c0 + 3
    nb, tgt, sgn = (i+1, i+2, -1) if step == "a" else (i-1, i-1, +1)
    items = [it for it in F.all_items(R, first, second, True) if not (it[0] == 'nonneg' and it[1] == 2 and it[2] != nb)]
    items.append(('unit', (0, tgt, c2, c3), -sgn))
    core = U.up_core(R, first, second, [i], items); c0_, var, lit, f = F.setup(R)
    if core is None: print(f"R={R} {order} step ({step}) at row {i}: not refuted by propagation"); return
    steps, used = U.up(R, first, second, [i], core); gp = [it for it in core if it[0] == 'GP']
    print(f"R={R} {order} step ({step}) at row {i}: goal chi(0,{tgt},c2,c3) = {sgn:+d}; {len(gp)} relations")
    for s in steps: print("    ", s)
if __name__ == "__main__":
    for a in sys.argv[1:]:
        R, order, i, step = a.split(':'); chain(int(R), order, int(i), step)
