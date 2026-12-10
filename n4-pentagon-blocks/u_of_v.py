# Addendum 27: the pentagon-block bound U(V) on C(V,4).  Pure arithmetic, no numpy.
def U(V):            # block sum of section 3
    rows = V - 4; B = rows // 3; r = rows % 3
    return sum(V - 3 - 3*t for t in range(B)) + r
def D(V):            # Theorem C value = conjectured maximum on C(V,4)
    b = (V - 3) // 2; return b * (b + 1) // 2
def M(V):            # Theorem M (n4-bounds): |deg| < this
    return (3*V*V - 11*V) / 16
assert all(U(V) == (V - 4)*(V + 1)//6 for V in range(7, 401))
assert all(U(V) >= D(V) for V in range(7, 401))
assert all(U(V) < M(V) for V in range(10, 401))     # at V = 9 both give |deg| <= 8
for V in (9, 11, 13, 15, 17, 19, 21, 31, 101):
    print(V, U(V), D(V), M(V))
