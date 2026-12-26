import json,sys
s=open('chk/Sanity.lean').read(); out='';ax=''
v=lambda p:'!['+','.join(map(str,p))+']'
data=[dict(M=1,pts=[[1,0,0,0],[0,1,0,0],[0,0,1,0]],y=[[1,1,1,0,1]])]
for M in map(int,sys.argv[1:]): data.append(json.load(open(f'h4_{M}.json')))
for d in data:
    M=d['M'];P=d['pts'];Y=d['y']
    out+=f"def a{M} (i : ℤ) : I4 := [{', '.join(v(p) for p in P[:2*M-1])}].getD (i + {M-1}).toNat ![0,0,0,0]\n"
    out+=f"def b{M} (i : ℕ) : I4 := [{', '.join(v(p) for p in P[2*M-1:3*M-1])}].getD i ![0,0,0,0]\n"
    out+=f"def c{M} (i : ℕ) : I4 := [{', '.join(v(p) for p in P[3*M-1:])}].getD i ![0,0,0,0]\n"
    out+=f"def y{M} (p : ℕ × ℕ) : I4 := [{', '.join(v(p[:4]) for p in Y)}].getD ({M} * p.1 + p.2) ![0,0,0,0]\n"
    out+=f"def k{M} (p : ℕ × ℕ) : ℤ := [{', '.join(str(p[4]) for p in Y)}].getD ({M} * p.1 + p.2) 0\n"
    out+=f"/-- a complete free {M} x {M} grid exists -/\ntheorem free{M} : ∃ (a : ℤ → V4) (b c : ℕ → V4), FreeGrid {M} a b c :=\n  ⟨_, _, _, free_of_check a{M} b{M} c{M} y{M} k{M} (by decide +kernel) (by decide +kernel)⟩\n\n"
    ax+=f"#print axioms Shapes.Grid.B365.free{M}\n"
open('chk/Sanity2.lean','w').write(s.replace('--DATA--',out)+ax)
