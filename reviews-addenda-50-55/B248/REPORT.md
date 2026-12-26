# REPORT, cold reader B248 (Claim H and Claim K)
Read: BRIEF.md, material/COMMON.md, material/P723.md (CORRECTIONS.md and P721.md are not in this folder). P723's bent-wall theorem is taken as proved.

## (1) Result in five lines
1. Claim H: CORRECT. The suggested map works as written; the choice of tau is free (any rational number); the hypothesis t_x > 0 is not even needed.
2. Claim K: CORRECT (split X by hyperplanes, use sub-families of a smaller hull, Cauchy-Schwarz).
3. The conditions on c, l are sufficient, not necessary in that form: what the proof really needs is a hyperplane through 0 that contains X with A strictly on one side and B strictly on the other. Both orientations work, and so does a hyperplane with no v2 term.
4. Exact test (fractions): 400 random shapes, 3,922 strict faces, the same before and after in all 400; the hypotheses of the bent wall hold in all 400. Both controls fail as they should.
5. Smallest shape with no such hyperplane: |X| = 2, |A| = |B| = 1 (exact, given below). |X| = 1 always has one (l = 0, c = t_x).

## (2) Quick test
PASSED. The rule in the BRIEF: strict faces are the same before and after, and the controls break. Data in section 4.

## (3) Statements with status
- H1 (PROVED, own). The map T(v) = (v1, h(v) + tau v1, v3, v4, v5) with h(v) = v2 - c v1 - l.(v3,v4,v5) is linear and invertible (it is triangular, with diagonal 1, 1, 1, 1, 1; its inverse is v2 = u2 - tau u1 + c u1 + l.u'). Images: x -> (1, tau, w_x); a -> (1, tau - (c + l.p), p); b -> (0, 1 - l.q, q). The only rescaling is b divided by 1 - l.q, which is > 0 because l.q < 1. That gives b' = (0, 1, q/(1 - l.q)), whose new q keeps first coordinate 0, so it stays in the plane {first coordinate 0} (this works because the plane goes through 0). a and x keep first coordinate 1 and are not rescaled. So t = tau for every x, and t - a2 = c + l.p > 0. The theorem's open half-space holds: the functional v1 + eps v2 is positive on the old vectors for small eps > 0 (on B it is eps, on A and X it is 1 + eps t), and invertible maps and positive scalings keep this. Faces: eta is supporting and zero exactly on {a,b,x} before if and only if eta∘T^(-1) is supporting and zero on the images after; positive scalings do not move rays. Distinct vectors stay distinct (different rays: b has v1 = 0, a and x have v1 = 1 and different v2 or w). So strict faces and their pairs correspond one to one, and the bound of the bent-wall theorem with |A|, |B|, |X| unchanged gives Claim H. tau plays no role (tau = 0 is fine). t_x > 0 is used nowhere. EXACT test below.
- H2 (PROVED, own). Claim K: assign each x to one of its hyperplanes; X = X_1 ∪ ... ∪ X_K, F_k the members with x in X_k. A strict face of the hull of A ∪ B ∪ X is a strict face of the hull of A ∪ B ∪ X_k (same eta), and "no pair twice" stays true for sub-families. The sign conditions use only A and B, and those are unchanged. So |F_k| ≤ 4(2|X_k||A||B|)^(1/2) + 19|X_k|. Sum over k: Σ |X_k|^(1/2) ≤ (K|X|)^(1/2), which gives the bound. With l = 0 and c = t this gives back P723's statement for K different numbers t (with a2 = 0); so K ≤ number of different t_x always.
- H3 (PROVED, own). Weaker conditions that are enough. Let g be any linear functional with g = 0 on X, g < 0 on A, g > 0 on B (or the reverse: then use -g). (i) The reverse sign of the brief's form, c + l.p < 0 for all p and l.q > 1 for all q: take -h; the new second coordinate -h + tau v1 is still invertible (diagonal entry -1), b gets l.q - 1 > 0, and a2 = tau + (c + l.p) < tau. (ii) No v2 term in g (g = alpha v1 + gamma.v'): gamma2 or gamma3 is nonzero (otherwise g = 0 on all b), so (v1, g + tau v1, v3, v2, one more of v4, v5) is a basis; b goes to (0, g(b), 0, 1, *), rescaled by g(b) > 0, and the new q have first coordinate 0. So the real condition is: **some hyperplane through 0 contains X and separates A strictly from B.**
- H4 (on "c1c2 < 0"; I read it as: the two quantities c + l.p and 1 - l.q have opposite signs, so A and B lie on the same side of the hyperplane). Then the proof breaks: b would have to be divided by a negative number, which turns its ray around and changes the cone. EXACT control: forcing that rescaling changes the set of strict faces in 199 of 200 shapes. In that case h ≤ 0 on all vectors and h = 0 exactly on X, so X spans a face of the cone. Whether the bound still holds then: NOT KNOWN (not tested). If "c1c2 < 0" means hyperplanes in Claim K whose numbers c have opposite signs: that is harmless, since each sub-family is treated alone.
- H5 (EXACT). Example with no separating hyperplane through X at all (so not of the brief's form either): x1 = (1, 1, 0, 0, 0), x2 = (1, 2, 1, 0, 0) (t = 1, 2; w = (0,0,0), (1,0,0)), a = (1, 0, -2, 0, 0), b = (0, 1, 0, 0, 0). Every g with g(x1) = g(x2) = 0 has g(a) = g(b) = -g1 (checked on a basis of that 3-dimensional space). This is as small as possible in X: with one x, l = 0 and c = t_x always work. More: if the w_x are affinely independent (at most 4 of them), some affine function c + l.w always fits the t_x, and only the sign conditions can fail. With 5 x in general position, or 2 with equal w and different t, no affine fit exists at all.

## (4) Proofs, data, how to run
Proofs: section 3. Program: `check_B248.py` (own, Fractions only). Strict face test: the 2-dimensional space of functionals that vanish on the triple; the other 13 to 12 vectors are projected into it and must be nonzero and lie in an open half-plane (exact test with cross products). Shapes: random rational c, l; p with c + l.p > 0; q = (0, q') with l.q < 1; w random with t_x = c + l.w_x > 0 and all t_x different; 2 to 5 points in each group; tau random rational.
Run: `python3 -I check_B248.py 400` (11 s).
Output:
- main: 400 shapes, 3,922 strict faces; same face set before and after: 400 of 400; bent-wall hypotheses (one t, t > a2, b = (0,1,0,*,*)): 400 of 400.
- control B (one b with l.q > 1, rescaled by the negative factor anyway): face sets equal in 1 of 200 only.
- control A (one a with c + l.p ≤ 0): face sets equal 200 of 200 (the map is still linear), but the hypothesis t > a2 fails in 200 of 200.
- Q5: g(a) - g(b) = 0 on all three basis functionals.
The sizes are tiny; the test checks the transformation, not the size of the bound (as in P723).

## (5) What does not work
- The case where A and B lie on the same side of every hyperplane through X (X then spans a face of the cone): this proof says nothing. Not tested.
- Claim K's constant needs K hyperplanes. For general t_x, K can be as large as the number of different t_x, so Claim K alone does not give unequal ratios in general.

## (6) What the main work should be
State Claim H in the coordinate-free form of H3 (a hyperplane through 0 that holds X and separates A strictly from B). Then the open question is reduced to: how many such hyperplanes are needed to cover X (Claim K needs K = o(n)), and the same-side case (X on a face). Stop the Claim H line here: it is a change of coordinates, finished.

## Verdicts
Claim H: CORRECT. Claim K: CORRECT.
