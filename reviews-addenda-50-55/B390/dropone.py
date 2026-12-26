import z3, time
from solve import build, SIX11
t0 = time.time()
for k in range(6):
    mem = [m for i, m in enumerate(SIX11) if i != k]
    s, _ = build(11, mem, use_r5=True, r5_form="table"); s.set("timeout", 60000)
    print("SIX11 without member %d: %s [%.0fs]" % (k+1, s.check(), time.time()-t0), flush=True)
# members 5 and 6 unordered (only t1<t2<t3<t4, t4<t5, t4<t6)
s, (tau, dr, t, _) = build(11, SIX11, use_r5=True, r5_form="table", order=[0])
s.add(t[0] < t[1], t[1] < t[2], t[2] < t[3], t[3] < t[4], t[3] < t[5]); s.set("timeout", 60000)
print("SIX11 with only t1<t2<t3<t4, t4<t5, t4<t6:", s.check(), "[%.0fs]" % (time.time()-t0))
