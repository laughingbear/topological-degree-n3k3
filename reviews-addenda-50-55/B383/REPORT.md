# B383: cold review of two claims (wave 2, solvers s10 and s04)

Reader B383, 2026-12-25. I wrote neither report and defend nothing.
Status words: PROVED = I derived it again here; EXACT = my own program, whole numbers and fractions only; READ ONLY; LOOKED UP = with the source named.

## 0. Table

| claim | verdict | what I did |
|---|---|---|
| s10 step 1: a member with its 3 corners is a cap | CORRECT. PROVED | derived again (section 1.2) |
| s10 step 2: covering statement (at most c(n/k)^2 sets of at most 2k points holding every cap of at most k points) | CORRECT, GIVEN the published lemma. The derivation from the lemma is PROVED here; the lemma itself is LOOKED UP in two later papers that quote it, NOT in Matousek's own 1992 paper (I could not open it) | derived from the lemma step by step (1.1). Constant multiple is 2 as claimed. Two repairs to the wording: the inside point O is not needed; "caps on all sides" need TWO cuttings (factor 2 in c) plus a small shift of the hyperplane |
| s10 step 3: L is nondecreasing | CORRECT. PROVED | derived again in full (1.3); the report's one line is right but leaves out the case of a triangle on the chosen tetrahedron |
| s10 step 4: THEOREM Q, L(n) <= c(n/k)^2 L(2k) for 3 <= k <= n | CORRECT as stated, GIVEN the lemma. PROVED from it | 1.4 |
| s10 step 5: two consequences | CORRECT. PROVED | 1.5 |
| s10, dimensions | the same argument gives the scale n^2 in dimensions 4 AND 5 (not only 4) | 1.6 |
| s10, "empty or trivial?" | not empty, not implied by random subsets (those lose a factor n/K); it is a standard use of a standard tool | 1.6 |
| s04 step 2: hinge lemma, kappa = theta/(7 Lam^2) | CORRECT. PROVED, with the better constant theta/(3 Lam(Lam-1)) | full proof (2.1); 400 random D by linear programs + 11 568 random cases, no violation; EXACT on 4 orbit sets of mine, 0 violations in 33 339 cases |
| s04 step 3: balanced pair; three hinged corners give one | CORRECT AFTER REPAIR (small): needs "hinged corners have no zero coordinate" (or: the function is not 0 on all of the corner's non-zero coordinates). PROVED | 2.2; EXACT on my own orbit sets (80 and 90 points): 1444 and 974 faces with three hinged corners, every one contains a balanced pair |
| s04 step 4: at most C n^(2-1/k) members for r boxes of k maps | CORRECT. PROVED, in a stronger and simpler form (Theorem H: at most (10B+1)·R·n members, R = number of chains of ONE map). C depends on the eigenvalues of the one map with distinct eigenvalues and on r (as r^(1/k)); NOT on h or on the other maps | 2.3 |
| s04 script check_orbits.py | runs, reproduces the report's numbers; its face test is right (in general position). It tests a DIFFERENT, stronger statement ("two corners at exponent distance <= 1") which nobody proved; for the statement of steps 3-4 its sets are too small (every pair is balanced there) | READ and re-run after my own work (2.5) |

## 1. Claim 1 (solver s10): Theorem Q

Setting. P = n points of 4-space, no 5 on a hyperplane, all corners of their convex hull. Face, family, member, L(n) as on the sheet. L(m) is used for m >= 5.

A CAP of P is a set of the form P ∩ H, H an open half-space (all points of P strictly on one side of some hyperplane). The report takes only half-spaces that do not contain a fixed inside point O; that is a part of all caps, so covering all caps covers those. O plays no role below.

### 1.1 The covering statement, derived from the published lemma

**Published lemma (shallow cutting lemma; LOOKED UP, not in the original).** For n hyperplanes in d-space, none vertical, the LEVEL of a point x is the number of the hyperplanes strictly below x. For 1 <= k <= n and 1 <= r <= n there is a finite set of simplices (possibly unbounded, full-dimensional) whose union contains every point of level at most k, each simplex crossed (in its interior) by at most n/r of the hyperplanes, and the number of simplices is at most C_d · r^floor(d/2) · (1 + k·r/n)^ceil(d/2), C_d depending on d only.
Sources I could read: Har-Peled, Kaplan, Sharir, "Approximating the k-level in three-dimensional plane arrangements" (https://arxiv.org/abs/1601.04755 ; gives the size as O(q^ceil(d/2) r^floor(d/2)) with q = k(r/n) + 1, the level as the number of hyperplanes vertically below, simplices each crossed by at most n/r hyperplanes); Chan and Tsakalidis, SoCG 2015 (https://drops.dagstuhl.de/storage/00lipics/lipics-vol034-socg2015/LIPIcs.SOCG.2015.719/LIPIcs.SOCG.2015.719.pdf ; same definitions, full citation J. Matousek, Reporting points in halfspaces, Computational Geometry 2(3):169-186, 1992). Both credit Matousek 1992. I did NOT see the 1992 paper itself, so the lemma's number in that paper, and whether it asks for hyperplanes in general position, are unchecked. The derivation below does not depend on whether the simplices are open or closed or on how "crossed" treats the boundary.

**Covering statement (form I stand behind).** There is a constant c_0 such that for every n-point set P in 4-space and every whole k with 1 <= k <= n there are at most c_0·(n/k)^2 subsets S_1, S_2, ... of P, each with at most 2k points, such that every cap of at most k points lies in one of them. (c_0 = max(8·C_4, 1).)

Proof.
(i) Trivial range. If k >= n/2 take the single set S_1 = P (at most 2k points). So let k < n/2.
(ii) Duality. Write a point as p = (p', p_4), p' in 3-space. To p belongs the hyperplane p* = { x : x_4 = p'·x' - p_4 }. To a non-vertical hyperplane g = { x : x_4 = a'·x' - a_4 } belongs the point g* = (a', a_4). Then: p lies strictly above g  <=>  p_4 > a'·p' - a_4  <=>  a_4 > p'·a' - p_4  <=>  g* lies strictly above p*. So the cap "points of P strictly above g" is { p : p* strictly below g* }, and its size is the level of g* among the n hyperplanes p*.
(iii) A good hyperplane for every cap. Let C be a cap, cut off by the affine function f (C = points with f < 0). Replace f by f + s with s > 0 smaller than every |f(p)| not zero: now no point of P has f = 0 and C is unchanged. All conditions are now strict, so f can be moved a little more so that its hyperplane g is not vertical. So: C is exactly the set of points strictly above g, or exactly the set strictly below g, with g non-vertical and through no point of P. Then g* lies on no p*.
(iv) Caps "above". Apply the lemma to the n hyperplanes p*, d = 4, r = n/k: at most C_4·(n/k)^2·2^2 simplices, each crossed by at most k hyperplanes. Keep only the simplices that contain a point x of level at most k lying on no hyperplane p* (the others are not needed, see the second claim). For a kept simplex D put S_D = { p : p* passes strictly below at least one point of D }.
 Claim: S_D has at most 2k points. Take x in D of level at most k and on no hyperplane p*. Let p be in S_D, so p* is strictly below some x1 in D. Either p* is strictly below x (at most k such p), or p* is strictly above x. In the second case x and x1 lie in D strictly on opposite sides of p*; if p* missed the interior of D, all of D (the closure of its interior) would lie on one closed side of p*, which is false; so p* crosses the interior of D (at most k such p). Total at most 2k.
 Claim: a cap C of at most k points of the kind "above g" lies in some S_D. The point g* has level |C| <= k and lies on no p*, so it lies in a simplex D of the cutting and D is kept, and every p in C has p* strictly below g*, so p is in S_D.
(v) Caps "below". One cutting covers only the caps that open upward (in the report's picture with O: only the caps that do not contain the direction that the chart sends to infinity). For caps "strictly below g" reflect the fourth coordinate (x_4 -> -x_4) and repeat (iv). This doubles the number of sets: at most 2·4·C_4·(n/k)^2 in all. Vertical hyperplanes were removed in (iii). QED.

So the report's step 2 is right, with constant multiple exactly 2. What the report left unsaid: two cuttings (above and below), the shift in (iii), and that O is not needed.

Remark (PROVED for bounded simplices only). S_D is the union of at most 5 caps, each of at most 2k points: p* is strictly below some point of D exactly when it is strictly below one of the 5 corners of D.

### 1.2 A member with its three corners is a cap (step 1). PROVED
Let t = {a, b, c} be a face: an affine f is 0 at a, b, c and > 0 at all other points of P. Let s > 0 be smaller than all those positive values. Then f - s is < 0 at a, b, c and > 0 at all other points: {a, b, c} is a cap of 3 points.

### 1.3 L is nondecreasing (step 3). PROVED
Let P have n >= 5 points and a family F. conv P is bounded by tetrahedra; each tetrahedron T has an affine g_T that is 0 on T and > 0 at all other points of P. Every triangular face lies in exactly two of the tetrahedra. Fix one tetrahedron T and let z be its centre. For every other tetrahedron T' we have g_T'(z) > 0 (g_T' >= 0 on conv P, and 0 only on T'). Take q very near z with g_T(q) < 0, and in general position to P. Then g_T'(q) > 0 for all T' != T.
- q is outside conv P, so q is a corner of conv(P + q). Every old point lies on at least 4 tetrahedra, so on some T' != T, and T' still bounds the new hull (g_T' > 0 at q): old points stay corners.
- An old triangular face t lies on two tetrahedra T1, T2. If neither is T, g_T1 + g_T2 is 0 on t and > 0 at all other old points and at q. If T1 = T: (g_T + g_T2)(q) = g_T(q) + g_T2(q), and g_T2(q) is near g_T2(z) > 0 while g_T(q) is as near 0 as we like; so again > 0 at q. So t is a face of the new set.
So F is a family of the (n+1)-point set and L(n+1) >= L(n). (The report's line is right; the case T1 = T is the one it skips.)

### 1.4 THEOREM Q (step 4). PROVED from the covering statement
**Theorem Q.** With c = max(c_0, 1), c_0 as in 1.1: L(n) <= c·(n/k)^2·L(2k) for all whole n, k with 3 <= k <= n. Hence L(n)/n^2 <= 4c·L(K)/K^2 for every even K with 6 <= K <= n.
Proof. Take P with n points and a family F with L(n) members, and the sets S_i of 1.1 for this k. Every member is a cap of 3 <= k points (1.2), so its corners lie in some S_i; assign it to one such i. The members assigned to i: their corners lie in S_i; deleting the other points keeps them faces (the same function f works); two of them still share at most one corner; S_i is in general position and all its points are corners of conv S_i. If S_i has at least 5 points this is a family of S_i, so at most L(|S_i|) <= L(2k) members (1.3; and L(2k) >= L(n) when 2k > n). If S_i has at most 4 points it holds at most 1 member (two triangles on 4 points share an edge), and L(2k) >= L(6) >= 1. Add over the at most c_0(n/k)^2 sets. Second form: k = K/2. QED.

### 1.5 The two consequences (step 5). PROVED
(1) If L(K_j)/K_j^2 -> 0 along one sequence K_j -> infinity, then L(n)/n^2 -> 0. Proof: if K_j is odd replace it by the even number K_j - 1; since L(K_j - 1) <= L(K_j), the quotient still tends to 0. Given eps pick an even K >= 6 with 4c·L(K)/K^2 < eps; then L(n) < eps·n^2 for all n >= K.
(2) If L(n_j) >= eps·n_j^2 for a sequence n_j -> infinity, then L(K) >= (eps/4c)·K^2 for every even K >= 6 (a fixed share at EVERY size), and for every k >= 3 and every such n_j >= k the n_j-point set has a subset of at most 2k points holding at least (eps/c)·k^2 members of its family (pigeonhole over the at most c(n_j/k)^2 sets). Both right.
"The share cannot oscillate" means exactly: limsup L(n)/n^2 <= 4c · liminf L(K)/K^2.

### 1.6 Dimensions; is it empty or trivial? (my own assessment)
- Dimensions. The number of sets is of order (n/k)^floor(d/2). d = 2, 3: n/k sets, bound of order n·k, nothing at scale n^2. d = 4 AND d = 5: (n/k)^2 sets, so Theorem Q holds word for word for points in 5-space, with L replaced by the same number for 5-space. d = 6, 7: (n/k)^3 sets, bound n^3/k >= n^2, empty (as it must be: in 6-space all triples can be faces). So the report's "dimension 4 enters" is not exact: the argument cannot tell 4 from 5. I do not know whether the wall is open, true or false in 5-space; if it is false there, Theorem Q cannot be the step that uses the dimension. (floor(d/2) is the same exponent as in the count of faces of convex shapes: of order n^2 triangles in 4- and 5-space, n^3 in 6-space.)
- Not empty. Alone it gives only L(n) <= (2c/3)·n^2. Its content is the comparison of two sizes.
- Not implied by random subsets. A random K-subset keeps each member with chance about (K/n)^3, so L(K) >= L(n)·K(K-1)(K-2)/(n(n-1)(n-2)), that is L(n)/n^2 <= about (n/K)·L(K)/K^2. This is weaker than Theorem Q by the factor n/K, and it does not give "fixed share at every size".
- Not a fact about triple systems in general (my own sketch, not checked line by line): choose triples at random with chance c/n each and delete clashes; one gets order n^2 triples no two sharing a pair, but for n^(1/3) << K << n no K-set holds more than (K/n)^(1/2)·K^2 triples. So consequence (2) is geometric.
- Honest size of the result: correct, short, a textbook use of the shallow cutting lemma (the same step as in half-space range reporting). It does not bring the wall nearer: any gain over the constant 4c is the wall itself (the report says so, T5).

## 2. Claim 2 (solver s04): hinge lemma and its count

Vector form. Points are vectors of R^5 (a point p of 4-space is (1, p)); multiplying a vector by a positive number changes nothing. P = finite set of vectors. A triple of P is a FACE if a linear function y(x) = y_1 x_1 + ... + y_5 x_5 is 0 at its three corners and > 0 at all other vectors of P. Family as before; N = its size; n = number of points.

D = diagonal map of R^5 with entries d_1, ..., d_5, all positive and all different. Numbers attached to D:
 Lam = d_max/d_min;  theta = smallest |d_l - d_l'| / d_min over l != l' ("relative gap": this is the weakest reading; every other reading, such as |d_l - d_l'| >= theta·max(d_l, d_l') or d_l/d_l' >= 1 + theta, implies it);  rho = smallest |log(d_l/d_l')| over l != l' (rho >= log(1 + theta/Lam));
 kappa = theta/(7·Lam^2) (the report's value; any kappa up to kappa_0 = theta/(3·Lam·(Lam-1)) works);
 B = 1 + 4·log(1/kappa)/rho.
Definitions that make the proofs work:
- ORBIT NEIGHBOURS of a in P: Da and D^(-1)a (up to positive multiples).
- INTERIOR point (= HINGED corner when it is a corner of a face): a point a of P such that both orbit neighbours belong to P and all five coordinates of a are non-zero.
- BALANCED PAIR {a, b}: for some two indices l != l', kappa^2 <= |a_l·b_l'| / |a_l'·b_l| <= kappa^(-2). This depends only on the two points (not on any face, and not on positive multiples).
- CHAIN: P splits into maximal runs a, Da, D^2 a, ... (up to positive multiples). A point that D only multiplies by a number (an eigenvector; it has zero coordinates) is a chain of length 1. R = number of chains. A point is interior exactly when it is not the first or last point of its chain (and has no zero coordinate).

### 2.1 Hinge lemma (step 2). CORRECT. PROVED
**Lemma 1.** Let t_1, ..., t_5 be real, not all 0, with (a) t_1 + ... + t_5 = 0, (b) d_1 t_1 + ... + d_5 t_5 >= 0, (c) t_1/d_1 + ... + t_5/d_5 >= 0. Let M = largest |t_l|. Then at least three indices have |t_l| >= kappa_0·M, kappa_0 = theta/(3 Lam (Lam - 1)); so also with kappa = theta/(7 Lam^2) <= kappa_0.
(Use: t_l = y_l·a_l; then (a) is y(a) = 0, (b) is y(Da) >= 0, (c) is y(D^(-1)a) >= 0.)
Proof. Five different numbers with gaps at least theta·d_min give Lam >= 1 + 4·theta, so kappa_0 <= 1/(12(1 + 4 theta)) < 1/12. Suppose at most two indices have |t| >= kappa_0·M. Let l be an index with |t_l| = M, and T = t_l.
 One index only: then |t_1 + ... + t_5| >= M - 4·kappa_0·M > 0, against (a).
 Exactly two, l and l'; the other three indices j have |t_j| < kappa_0·M. From (a), t_l' = -T - (sum of the three t_j). Put this into (b) and (c):
  sum d·t = T(d_l - d_l') + sum over the three j of (d_j - d_l')·t_j,
  sum t/d = T(1/d_l - 1/d_l') + sum over the three j of (1/d_j - 1/d_l')·t_j.
 The two main terms T(d_l - d_l') and T(1/d_l - 1/d_l') are non-zero with OPPOSITE signs. If the first is negative: it is <= -M·theta·d_min, while the rest is in absolute value < 3·kappa_0·M·(d_max - d_min) = 3 kappa_0 M d_min (Lam - 1) <= M·theta·d_min/Lam (or the rest is 0); so sum d·t < 0, against (b). If the second is negative: |1/d_l - 1/d_l'| = |d_l - d_l'|/(d_l d_l') >= theta·d_min/d_max^2, and the rest is < 3·kappa_0·M·(1/d_min - 1/d_max) = 3 kappa_0 M (Lam - 1)/d_max = M·theta·d_min/d_max^2 (or 0); so sum t/d < 0, against (c). QED.
The report's two-line proof is this argument; its constant 7·Lam^2 is safe.

### 2.2 Balanced pairs (step 3). CORRECT AFTER REPAIR. PROVED
**Lemma 2.** Let t be a face with function y, and a, b two corners of t that are interior points. Let I(a) = set of indices l with |y_l a_l| >= kappa·max_j |y_j a_j|, same for b. If I(a) and I(b) have two common indices l != l', then {a, b} is a balanced pair.
Proof. y is not the zero function and a has no zero coordinate, so M_a = max_j |y_j a_j| > 0; same for b. (This is the repair: the report does not say it. Without it, for a point with zero coordinates y could be 0 on all its non-zero coordinates, all t_l = 0, and the ratio below is 0/0.) For l, l' in I(a): kappa·M_a <= |y_l a_l|, |y_l' a_l'| <= M_a, so kappa <= |y_l a_l|/|y_l' a_l'| <= 1/kappa; same for b. Divide: |a_l b_l'|/|a_l' b_l| = (|y_l a_l|/|y_l' a_l'|)·(|y_l' b_l'|/|y_l b_l|) lies between kappa^2 and kappa^(-2). QED.

**Lemma 3.** A face with three interior corners contains a balanced pair.
Proof. For each corner a: y(a) = 0, and y(Da) >= 0, y(D^(-1)a) >= 0 because Da and D^(-1)a are points of P and y >= 0 on P. By Lemma 1, |I(a)| >= 3. Three subsets A, B, C of {1, ..., 5} with at least 3 elements each cannot pairwise share at most one element: |A ∪ B ∪ C| >= |A| + |B| + |C| - |A∩B| - |A∩C| - |B∩C| >= 9 - 3 = 6 > 5. So two corners share two indices; Lemma 2. QED.
The dimension is used exactly here: with 6 coordinates (points of 5-space) the sets {1,2,3}, {3,4,5}, {5,6,1} share pairwise one index and the count does not close. The report's remark is right.

### 2.3 The count (step 4). CORRECT; stronger form. PROVED
**Theorem H.** Let P be a finite set of n vectors of R^5, D as above, every point with both orbit neighbours in P having no zero coordinate, and R the number of chains. Then every family has N <= (10·B + 1)·R·n members.
Proof. (i) Members with a corner that is NOT interior: such a corner is the first or last point of a chain, at most 2R points; a point lies in at most (n-1)/2 members (their other pairs of corners are disjoint); so at most R(n-1) members.
(ii) Members with three interior corners: each contains a balanced pair (Lemma 3), and a pair of points lies in at most one member. So their number is at most the number of balanced pairs.
(iii) Balanced pairs between a chain {D^i h} of length m_1 and a chain {D^j h'} of length m_2 (the same chain allowed). For a = D^i h, b = D^j h': |a_l b_l'|/|a_l' b_l| = (d_l/d_l')^(i-j) · |h_l h'_l'|/|h_l' h'_l|. Balanced through (l, l') means |(i - j)·log(d_l/d_l') + const| <= 2·log(1/kappa): the whole number i - j lies in an interval of length 4·log(1/kappa)/|log(d_l/d_l')|, at most B values; each value of i - j has at most min(m_1, m_2) pairs (i, j); there are 10 pairs {l, l'} (the report's "10 slabs"). So at most 10·B·min(m_1, m_2) balanced pairs. Sum over pairs of chains: at most 10·B·R·n.
(iv) Add (i) and (iii). QED.

**Corollary (the report's step 4).** P = r boxes { G_1^(i_1)···G_k^(i_k) h_s : 0 <= i_1, ..., i_k < m }, all n = r·m^k points different, G_1 diagonal with five different positive entries, the points without zero coordinates. Take D = G_1: R = r·m^(k-1) chains of length m, so N <= (10B + 1)·r·m^(k-1)·n = (10B + 1)·r^(1/k)·n^(2 - 1/k).
- "Interior corner" = 0 < i_1 < m - 1 (only the direction of G_1 matters). Corners on the border in that direction are counted in (i): 2·r·m^(k-1) points, at most n/2 members each.
- C = (10B + 1)·r^(1/k). B depends only on the five entries of G_1 (through theta, Lam, rho). C does NOT depend on the base vectors h_s nor on G_2, ..., G_k; these need not be diagonal, need not commute, and the box shape is not used. The report's "C depending on maps and h" is true but weaker than what holds.
- In plain 4-space words: D acts on points of 4-space as the diagonal map with entries d_2/d_1, ..., d_5/d_1 (all different, positive, different from 1); a chain is a run p, Ep, E^2 p, ... of that map E.
- Test T4 of the sheet: the 4 x m grid has four corners b_j that are eigenvectors of G (chains of length 1, never interior), and every member has such a corner; they are counted in (i), which allows up to (n-1)/2 members per such point. No clash with the 4m members.

### 2.4 My own numerical and exact tests
Programs in this folder: hinge_numeric.py, orbit_exact.py, lp_crosscheck.py.
- Hinge lemma, random data (floating point): for 400 random D (four kinds of spacing) I computed by linear programs the true smallest possible value of (third largest |t_l|)/(largest |t_l|) under (a), (b), (c). It was never below kappa_0; smallest quotient (true value)/kappa_0 = 1.21, (true value)/(theta/(7 Lam^2)) = 5.19. So kappa_0 is close to best possible and the report's constant has a factor 5 to spare. 11 568 random admissible t: no violation.
- EXACT, my own orbit sets, D = diag(1, 10, 100, 1000, 10000) (theta = 9, Lam = 10^4, kappa = 9/(7·10^8)):
 set A = two chains of 40 points, base vectors (1,1,1,1,1) and (1,2,1,3,1): 80 points, all corners; 2016 triangular faces, 1088 edges, and triangles = 2(edges - corners) holds; 1444 faces have three interior corners; 2008 of the 3160 pairs are balanced (1960 with kappa_0); **every one of the 1444 faces contains a balanced pair (0 exceptions, both constants)**.
 set B = three chains of 30 points, base vectors (1,1,1,1,1), (1,2,1,3,1), (3,1,2,1,1): 90 points, all corners; 1612 faces, 896 edges, same relation holds; 974 faces with three interior corners; 3144 of 4005 pairs balanced; **0 exceptions**.
 Hinge lemma on the real faces (exact): for every face, each interior corner and three functions (the two extreme ones and their sum): 16 038 + 12 042 cases (and 4 338 on a 40-point set, 921 on the 21-point set below), hypotheses (a), (b), (c) hold exactly and the third largest term is never below kappa times the largest; the smallest quotient seen is 0.0095, against kappa = 1.3·10^(-8).
 The face list of a small set (21 points) agrees with an independent floating-point test by linear programs (167 = 167).
- WARNING on small sets. With the lemma's kappa, two points of one chain whose exponents differ by at most 8 are balanced whatever D is (because 1/kappa >= 28·Lam and Lam is at least the fourth power of the smallest ratio of two entries, so 2·log(1/kappa) >= 8·rho + 6.6); for my D, by at most 15. On short chains EVERY pair is balanced and the statement "contains a balanced pair" is empty. On my 21-point set (D = diag(1,2,3,5,7), 3 chains of 7; only 18 of its 21 points are corners) all 210 pairs are balanced. That is why I went to chains of 40 and 30.
- What the sets really show (EXACT, not proved by anyone): in every face with three interior corners, two corners have exponents differing by at most 1 (best |log ratio| at most log 10 = one step, where the lemma allows 36.3). The lemma is far from sharp on these sets.

### 2.5 The solver's script (read and run after the above)
check_orbits.py: three chains of 7 or 11 points, D = diag(16,8,4,2,1) or diag(81,27,9,3,1). Output reproduced: (21 points, 136 faces, 37 with interior corners, worst distance 1), (33, 276, 109, 1), (21, 136, 35, 1), (33, 268, 99, 1). Its face test (one point's test vector has all others strictly on one side) is right when no 5 points lie on a hyperplane through the origin; it does not check that, nor that all points are corners. It tests "two corners at exponent distance <= 1", which is STRONGER than steps 3-4 and unproved; it is not a test of the balanced-pair statement with kappa (for these sets every pair is balanced, by a hand estimate: kappa^(-2) is 3.2·10^6 and 5.3·10^8, while for two neighbouring indices the ratio is at most 2^10·20 and 3^10·20, about 2·10^4 and 1.2·10^6). So the report's sentence "Exact integer check ... every face with interior corners has two corners at exponent distance <= 1" is true as a computation and should be read as an observation, not as a check of step 4.

## 3. What I did not check
- Matousek's 1992 paper itself (statement number, exact hypotheses such as general position of the hyperplanes, whether r may be any real number between 1 and n). I read the lemma only as quoted in arXiv 1601.04755 and in LIPIcs.SOCG.2015.719. The value of the constant C_4 is not known to me. Before the project cites Theorem Q, one person should open the 1992 paper.
- Whether the wall is open in 5-space (matters for the remark in 1.6).
- The random-triple-system sketch in 1.6 (order of magnitude only).
- General position (no 5 vectors on a hyperplane through the origin) of my sets A and B in full; I checked: all points are corners, no triple has a fourth point on all its hyperplanes, and triangles = 2(edges - corners).
- Step 1 and step 5 (statement LC) of the s04 report, and steps 6 and the dead ideas of the s10 report: not part of the task, READ ONLY.
- Theorem H says nothing for sets that are not unions of long chains of one diagonal map; I did not look at whether it extends (several maps with different eigenvector bases, non-diagonal maps).
