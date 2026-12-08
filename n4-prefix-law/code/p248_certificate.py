# P248 certificate: vector-wise periodicity of the max-plus iteration v_{n+1} = v_n (x) M from the start vector.
# If v_{n0+2}(s) = v_{n0}(s) + 3 for EVERY state s (same support), then by induction v_{n+2} = v_n + 3 for all n >= n0,
# so Value(n) = Value(n0 or n0+1) + 3*floor((n - n0)/2) for all n >= n0: finitely many n certify every V.
import pickle, json, time
t0 = time.time(); D = pickle.load(open("p247_chain.pkl", "rb")); M, start = D["M"], D["start"]
adj = {}
for (s, b, s2, b2), w in M.items(): adj.setdefault((s, b), []).append(((s2, b2), w))
v = dict(start); hist = [v]
for n in range(1, 41):
    nv = {}
    for st, val in v.items():
        for st2, w in adj.get(st, ()):
            if nv.get(st2, -99) < val + w: nv[st2] = val + w
    v = nv; hist.append(v)
n0 = None
for n in range(0, 39):
    a, b = hist[n], hist[n + 2]
    if set(a) == set(b) and all(b[s] == a[s] + 3 for s in a): n0 = n; break
print(f"P248 certificate: first n0 with v_(n0+2) = v_(n0) + 3 on every state: {n0}; support sizes {[len(h) for h in hist[:8]]}  [{time.time()-t0:.0f}s]")
vals = [max(h.values()) for h in hist]
print("Value(n):", vals)
if n0 is not None:
    print(f"=> for all n >= {n0}: Value(n) = Value({n0}) + 3*floor((n-{n0})/2) if n - {n0} even, else Value({n0+1}) + 3*floor((n-{n0}-1)/2).")
    print(f"   even V = n + 7 (n odd): Value = (3n+3)/2 = 3b - 3 = law(V) for all even V >= 10:",
          all(vals[n] == (3 * n + 3) // 2 for n in range(1, 41, 2)), "(checked n = 1..39 odd; n0 covers the rest)")
json.dump(dict(n0=n0, values=vals), open("p248_certificate.json", "w"))
