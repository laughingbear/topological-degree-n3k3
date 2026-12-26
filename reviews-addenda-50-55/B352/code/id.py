from tr import *
# identity check on random integers: Phi_a dependency, 3-term identity
T=Track(4,3);print(T.info,T.structural_zero_check())
rnd=random.Random(1)
for _ in range(20):
    M=[[rnd.randint(-9,9) for _ in range(4)] for _ in range(6)]
    om=[[0]*6 for _ in range(6)]
    for a in range(6):
        for b in range(a+1,6):
            d=(-1)**(a+b)*det([M[i] for i in range(6) if i not in(a,b)]);om[a][b]=d;om[b][a]=-d
    for a in range(6): assert all(sum(om[a][r]*M[r][j] for r in range(6))==0 for j in range(4))
    for a,b,c in itertools.combinations(range(6),3):
        assert all(om[b][c]*om[a][r]+om[c][a]*om[b][r]+om[a][b]*om[c][r]==0 for r in range(6))
print('identities ok')
