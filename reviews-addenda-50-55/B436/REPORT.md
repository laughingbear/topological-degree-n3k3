# B436 on P762: CORRECT AFTER REPAIR
- All 31 file shapes + 9 family shapes: every table number confirmed exactly (my.py, run1.log). All disjoint counts reached.
- One rule S(V,m) covers the family (R.py, rule.py). Cycle order, all shifts by even numbers: cyclic facets {i,i+1,j,j+1},
  minus {-2,-1,0,1},{-1,0,1,2},{-4,-3,0,1},{-3,-2,1,2},{-2,-1,1,2},{-m-1,-m,0,1},{-m+1,-m+2,1,2},
  plus {0,1,2,5},{-3,0,1,2},{-4,-2,0,1},{-1,0,2,4},{0,1,m,m+2},{-m-1,-1,0,1},{-m,-1,0,1}; m odd.
  File: m=7 (V=18,20,32,36), V-9 (22,24,40), 11 (28), 15 (48); V=16 best shape = S(16,9).
- Exact realisations every even V=24..82 with m=V-9 (allk.log); m=7 also V=38,40,44,60 (c40.py, real.py/cst.py).
- WRONG on page: "Not at 40": S(40,7) realised, beta 300, costs 20/26, 20>=V/2. Rule 3 fires at V=40.
- THEOREM (new, UNREVIEWED): realised for all large k. Proof: p_j=(1,e^{ijh},e^{2ijh}), h=2pi/k; q_j = p_j multiplied in plane r=1,2 (x=rh) by
  exp(-a x^2+c x^4 + i(s x - b x^3)), (s,a,b,c)=(.2494,.0756,-.0135,-.0319). Put corners in clusters of bounded label distance;
  a 5x5 determinant divided by the product of label distances tends to the product of the cluster determinants on 1,t,..,t^{r-1}
  (error order h/distance). limproof.py proves with fractions, for all integers j,l, that all these have the right strict sign.
  A wrong sign for infinitely many k would, after passing to a subsequence, contradict one of them. So the listed tetrahedra are facets;
  they form a closed 3-manifold, hence are the whole boundary. k0 not explicit; high-precision test of the fixed parameters: ok at V=400,600,1000, not at V<=300.
