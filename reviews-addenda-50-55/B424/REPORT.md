# B424, cold reading of P902 (with P822 sections 2-5, 7, rule 3)
VERDICT: Theorem 3 CORRECT AFTER (small) REPAIR. No gap that threatens it.
P822 2, 3 (L1, L2), 4 (L3), 5 (L4, L5), 7: CORRECT, rederived (sym.py for formulas, inequalities by hand).
P902 2(a) correct; 2(b) correct after repair (one eps for all choices); 2(c) correct, one-ray step needs the link argument;
Lemma C correct after repair (filling argument in Step 2; polygon with straight corners; layers fit); section 4 correct after repair (all A_i on G).
Repairs:
R1 eps: finitely many strict signs over finitely many choices, take one eps for all.
R2 one ray: link-degree argument of Lemma 5 applied to p*G, or: star of o in the fan K.
R3 fill: chain sum v*d has border Delta - star(v); all positive; cover number = 1[0*Delta]-1[0*star(v)].
R4 straight corners: strictly convex corner v, neighbours a,b; cut ab, or v to the farthest corner in closed triangle vab.
R5 whole complex: positive chain, coefficients 1, border = octahedron; cover number 1 + link argument gives face-to-face.
R6 every N_i nonempty: i<0 has near cell e=i+1 (right), i>=0 has near cell e=i (top); so all A_i on G.
Tests: my.py, run.py, sym.py, extra.py; exact fractions; m=5,6,7,8 all switch choices, m=10,13 samples; rule 2 m=5..8.
Not checked: literature claims, P827, P901, book p.398.
