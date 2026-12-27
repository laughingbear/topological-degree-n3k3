# The model problem has fewer than order n² members, and the plane problem at most order n^(3/2)·log n (Addendum 54)

> **Since 2026-12-27:** the general case called open below, (2C), is proved with the bound o(n²), also without an uphill direction and with bent walls on both sides, and with it the constant 1/8: [../n4-one-eighth/](../n4-one-eighth/README.md) (checked in Lean; no human has checked it). That result has no rate; the bounds with a power of n on this page do not follow from it.

> **Status.** Written on 25 December 2026 and revised on 26 December. Sections 1 to 9 of this text were read once by a reader who did not write them (B545, B547), sections 10.1 to 10.4 by B548, 10.5 and an earlier form of 10.6 by B549, the present 10.6, 10.7, 10.8 and the lines that belong to them by B561; the repaired sentences and their proofs by B560. The proofs of 10.7 and 10.8, in files of their own, had two readers each, except the computer proof of Theorem 54.38, which was added last and had one (B563). All repairs are worked in; the last small repairs, and the lines on later Lean checks, have been read again only by the session that put them in (section 17).
>
> **Who did this and who checked it.** The statements, proofs, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed.
>
> **Lean.** Checked in Lean, with no assumption left: Theorem 54.8 in one chart (model problem with one uphill direction), Theorem 54.10 (one curve, signs (+)) and Theorem 54.25 (Theorem J of section 10: free ratios and one bent side, **with one direction that is uphill for all triples**; its second statement, the bound n^(7/4) for families in which the members of each b follow each other, in one chart only). The grid theorem of Addendum 53, which Theorem 54.14 uses, is also checked in Lean. **Theorem 54.14 (the model problem) is NOT Lean-checked.** Lean proves it from two named published theorems that it takes as assumptions: Freiman's theorem in the whole numbers, and the theorem of Furstenberg and Katznelson in its finite form. Nothing else in this addendum is checked in Lean (apart from steps of these proofs, see section 12).

This note belongs to Bihan's question for n = 4: how large can the topological degree be, compared with V², for convex shapes with V corners in 4-space? [Addendum 50](../n4-one-sixth-all-shapes/README.md) reduces the constant 1/8 to a statement about triangular faces of which no two share an edge. The present note settles a special case of that statement, the *model problem*, and a second special case, the *plane problem*. **It does not settle the statement itself, and it does not prove 1/8.**

## Plain-language summary

**The question.** Take three groups of n points and a convex shape made from them. Look at faces that are triangles with one corner in each group. Choose as many of them as possible so that no two share an edge. Three groups of n points have n² pairs between two of the groups, so there can never be more than n² such triangles. Can one reach a fixed share of n², for arbitrarily large n? If this were possible, the known way to the constant 1/8 would be closed.

**The model problem.** Here the three groups sit in a special position. In ordinary space, take points P, P′ and B, form all sums p + p′, and take the convex hull of all sums together with B. Count edges from a sum p + p′ to a point b.

**What was shown.**
1. In the model problem the number of chosen edges is always smaller than every fixed share of n², once n is large. There is no condition on the points. The proof gives no rate.
2. If any one of the three groups lies in a plane, the number is at most a fixed multiple of n^(3/2)·log n. If P or P′ is the flat group, it is at most a fixed multiple of n^(3/2), and that order is reached.
3. In the plane problem, where one group is flat and lies across the other two, the number is also at most a fixed multiple of n^(3/2)·log n, and order n^(3/2) is reached.
4. In the plane problem, "smaller than every fixed share of n²" is already true if only every three of the triangles fit on a common convex shape, not all of them at once.
5. The o(n²) bound of point 1 also holds when the points b have boundedly many different "ratios" (section 7.4).

**The main picture.** Two "roofs" (lowest of n sloping planes each) stand over a plane. A curve runs through their cells. Take one ridge of the first roof and one ridge of the second. If one direction is uphill for everything, the curve can change only a bounded number of times between crossing the one and crossing the other. So a pair of ridges serves only a few points b, and a double count gives n^(3/2).

**Beyond the model problem (section 10).** In general position the points of the third group have many different ratios and the ridges may bend. For this we have partial results:

6. *With one direction that is uphill for all triples*: at most a fixed multiple of n^(3/2) if only the ridges of one roof bend, of n^(2 − 1/60) if the ratios are free, also if both happen together (Theorem J, checked in Lean).
7. *With no uphill direction*: if only the ridges of one roof bend, or if only the ratios are free, then for each fixed direction almost every member lies close to a line that belongs to it. For both together nothing is proved, except with one flat group (point 8). With one ratio and one bent side (bent by a bounded amount, |a₂| ≤ 1/2) a family of order n² is excluded if the slopes of the points of the second or the third group are spread out in the plane. This rests on the grid theorem and on published theorems (section 13).

8. *One group exactly in a 2-plane, the other two groups anywhere*: always smaller than every fixed share of n², once n is large; without a useful rate (section 10.7).
9. *Both roofs with bending ridges, one direction uphill for all triples*: at most a fixed multiple of n^(7/4) if the curve meets the members of each b (or of each a) one after the other. If all hubs have the same ratio, order n² could only occur if both kinds of bends fall with the level (section 10.8).
10. *No uphill direction, one roof bent, one ratio*: order n² is also excluded if the slopes of the b's lie on few lines, or if for growing n they spread out along fixed curved arcs, with no fixed share of them crowding at one point (section 10.8). With free ratios and straight ridges order n² is excluded if the slopes of the first or of the second group are spread out in the plane (54.36).

**What it does not say.** No rate for the model problem. Three groups in general position stay open: there both roofs may have bending ridges, and there need not be an uphill direction. Section 10.6 lists exactly what is missing. So neither the statement about two small groups in Addendum 50 nor the constant 1/8 follows.

## 1. Setting and words

"o(n²)" means: smaller than every fixed share of n² once n is large. |S| is the number of elements of S. log₂ is the logarithm to base 2.

### 1.1 The model problem
P, P′, B are finite sets of points in R³. The points of B are called **hubs**. A **member** is a triple (p, p′, b) for which some direction y has p as its only lowest point of P, p′ as its only lowest point of P′, b as its only lowest point of B, and y·(p + p′) = y·b. For points in general position these are exactly the edges [p + p′, b] of the convex hull of (P + P′) ∪ B. A **family** is a set of members in which no two have two entries in common: each of the pairs (p, p′), (p, b), (p′, b) is used at most once. So a family has at most |P||P′| members.

**The same with vectors.** Put (1, 0, p), (0, 1, p′), (1, 1, b) in R⁵. A triple of finitely many vectors is a **strict face** if some linear function is 0 on the three vectors and positive on all others of the configuration. A linear function (y₁, y₂, y) is 0 on (1, 0, p) and (0, 1, p′) and positive on the other vectors of these two groups exactly when p and p′ are the only lowest points and y₁ = −y·p, y₂ = −y·p′; on (1, 1, b) it then has the value y·b − y·p − y·p′. So members are the strict faces with one vector of each kind. In this language the model problem is one position of three groups of points in 4-space.

### 1.2 Roofs over a plane
Write y = (v, 1) or y = (v, −1) with v = (v₁, v₂) in the plane; these are two **charts**. A member has an open segment (at least) of good directions in the plane y·(p + p′ − b) = 0; after a small turn of the coordinates it has one with y₃ ≠ 0. In a chart every p, p′, b becomes an affine function of v; we use the same letter. Its **gradient** is (p₁, p₂) in both charts.

We need a little more generality. Let P and Q be finite sets of affine functions of the plane and X a finite set of hubs x = (t_x, w_x) with a number t_x > 0 and an affine function w_x. Put

f = min of the p in P, g = min of the q in Q, F_x = f + t_x·g − w_x.

f and g are concave and piecewise linear ("roofs"). The **cell** of p is the open convex set where p is strictly smaller than all other functions of P; the same for q. A **member** (p, q, x) has a point v inside the cell of p and inside the cell of q with F_x(v) = 0 and F_y(v) < 0 for all other hubs y. A **family** uses each pair (p, q), (p, x), (q, x) at most once.
- **Model problem:** t_x = 1 for all x, Q = P′, w_x = b. (One chart. The model problem is the union of its two charts.)
- **Plane problem:** t_x > 0 arbitrary, and every w_x is a constant h_x. In R⁵ these are the vectors (1, 0, p), (0, 1, q), (1, t_x, 0, 0, h_x): the third group lies in a 3-dimensional subspace, so as points of 4-space in a plane, and it lies across the hyperplanes of the other two groups.

Γ = {v : max over x of F_x(v) = 0}. Every member has its point on Γ. A **wall** of f is the line p = p* between two neighbouring cells; the same for g.

**Members survive two operations.** (i) *Small moves:* the conditions are finitely many strict inequalities and one equation, F_x(v) = 0. If the three vectors of a member are linearly independent, it survives every small enough move of all vectors. (ii) *Splitting:* if P₁ ⊂ P, Q₁ ⊂ Q, X₁ ⊂ X contain the three entries of a member, it is a member of the smaller configuration, with the same point v. (At v the smaller roofs have the same values as f and g, and fewer conditions are left.) So a family splits into families of the parts.

**General position.** By (i) we may assume, where nothing else is said: no two gradients are parallel; no line {p = p*} equals a line {q = q*}; Γ passes through no corner of a cell and through no crossing of an f-wall with a g-wall, and no piece of Γ runs along a wall. Members with dependent vectors have to be taken out before. In the model problem such a member has b = p + p′; then F_b ≤ 0 with equality only where p and p′ are lowest, so b has only this member, and at most |B| members are lost. In the plane problem p + t_x·q is then the constant h_x; the same reason applies, at most |X| members.

### 1.3 Uphill direction
**(DIR)** holds for a configuration (P, Q, X) if there is a direction e in which p + t_x·q − w_x strictly grows for **all** p in P, q in Q, x in X. We then turn the plane so that e = (1, 0), "east", and call v₂ the **height**. Under (DIR) every F_x strictly grows to the east, so Γ has exactly one point at each height: Γ is a graph over the height. We run along Γ upwards. An **arc** is a maximal piece of Γ that belongs to one hub.

## 2. Order n^(3/2) is reached

**Theorem 54.1 (ONE READER, and proof files EXACT with several programs; the order is known, see Credit).** *For every n ≥ 36 there are P, P′ with n points each, both flat, and a set B of at most n points with a family of at least n^(3/2)/4 − O(n) members in the model problem.*

**Proof.** In this section "lowest" is replaced by "highest" (change all signs). Put

x_i = (i/n, 0, −i²/(2n²)), v_j = (0, j/n, −j²/(2n²)) for 1 ≤ i, j ≤ n, and for a disc with centre C in R² and radius ρ the hub b = (C/n, (ρ² − |C|²)/(2n²)).

Let y = (ζ₁/n, ζ₂/n, 1), and g_b(ζ) = |ζ − C|² − ρ². Then

y·x_i = (ζ₁² − (ζ₁ − i)²)/(2n²), y·v_j = (ζ₂² − (ζ₂ − j)²)/(2n²), y·b = (|ζ|² − g_b(ζ))/(2n²).

So x_i and v_j are the only highest points exactly when (i, j) is the only nearest grid point of ζ, and (x_i, v_j, b) is a member if in addition g_b(ζ) = |ζ − (i, j)|² and g_b′(ζ) > |ζ − (i, j)|² for all other hubs b′. (*)

*Hubs.* Let ρ = √n/2 ≥ 3. Take discs of radius ρ whose centres are at least 2ρ + 4 apart, with C + [−(ρ + 2), ρ + 2]² inside [1, n]². Move the centres a little so that (i − C₁)² + (k + ½ − C₂)² ≠ ρ² + ¼ for all whole i, k.

*Crossings.* Let i be whole with |i − C₁| < ρ. On the line ζ₁ = i the squared distance to the grid is F(t) = (t − round t)² ≤ ¼. The function ψ(t) = g_b(i, t) − F(t) is ≤ (i − C₁)² − ρ² < 0 at t = C₂ and > 0 at t = C₂ ± (ρ + 1). Let t⁺ be its first zero above C₂ and t⁻ its first zero below. At t = t⁺ we have ρ² ≤ (i − C₁)² + (t − C₂)² ≤ ρ² + ¼, and t is no half-integer by the choice of the centres. For another hub, |ζ − C′| > (2ρ + 4) − (ρ + 1) = ρ + 3, so g_b′(ζ) > (ρ + 3)² − ρ² > ¼. So ζ = (i, t⁺) satisfies (*) with j = round(t⁺). The same for t⁻.

*Family.* For each hub take the whole numbers i with i − C₁ in [ρ/2, ρ − 1], every second one, with t⁺; and those with C₁ − i in [ρ/2, ρ − 1], every second one, with t⁻. At one hub all i differ. All j differ: for two columns at distances u < u′ from C₁ on one side, u′ ≥ u + 2, the squared heights over C₂ differ by at least (u′ − u)(u′ + u) − ¼ ≥ 2(ρ + 2) − ¼ > 2ρ, while the sum of the two heights is at most √(3ρ² + 1); so the heights differ by more than 2ρ/√(3ρ² + 1) > 1. Rows of the first kind lie above C₂ (the height is at least √(2ρ − 1) > 1), rows of the second kind below. If two hubs used the same (i, j), their points ζ, ζ′ would be less than 1 apart and the centres less than 2ρ + 3 apart, a contradiction. So this is a family, with at least ρ/2 − 2 members at each hub.

*Count.* With centres on a square lattice of spacing 2ρ + 4.1 there are m hubs with (√n − 6)² ≤ m ≤ n. The family has at least (√n − 6)²(√n/4 − 2) = n^(3/2)/4 − O(n) members. ∎

**Theorem 54.2 (TWO READERS, EXACT for a = 1 to 6).** *For every whole a ≥ 1 the plane problem has a family of a³ members with |P| = |Q| = |X| = a².*

**Proof.** *Base piece.* Coordinates (s, w), 0 < ε < 1/(4a), 1 ≤ i, j ≤ a. Put

p_i = s/(2i) + i/2, q_j = −s − 2ε²jw + ε²j², t_ij = i + εj, hub x_ij: 2t_ij·f + g = t_ij², point v_ij = (i² + 2iεj, j).

(Divide the hub by 2t_ij to get the form f + t_x g = h_x.) Then p_i(v_ij) = i + εj = t_ij, and for l ≠ i: p_l(v_ij) − p_i(v_ij) = (l − i)(l − i − 2εj)/(2l) > 0, because l − i is whole, not 0, and 0 < 2εj < ½. Further q_l(v_ij) + s = ε²((l − j)² − j²) is smallest only for l = j, and q_j(v_ij) = −i² − 2iεj − ε²j² = −t_ij². So (f, g)(v_ij) = (t, −t²) with t = t_ij, and all t_ij are different. For the hub with number T the value 2Tt − t² − T² = −(T − t)² is 0 for T = t and negative otherwise. So (p_i, q_j, x_ij) is a member: a², with a functions p, a functions q and a² hubs.

*Copies.* All gradients c = (1/(2i), 0) and (−1, −2ε²j) satisfy c·d > 0 for d = (1, −1/ε²). Take points V_r = (r, r²), r = 1, …, a, and λ_r(u) = u₂ − 2r·u₁, so λ_r(V_r′ − V_r) = (r′ − r)² ≥ 1 for r′ ≠ r. Let B_r(u) = λ_r(u)·d + μ·u₁·(1, 0), an invertible linear map for μ > 0. For small μ we have c·B_r(V_r′ − V_r) = (r′ − r)²·c·d + μ(r′ − r)c₁ > 0 for all c and r′ ≠ r. For a large number R replace each p, q by its a copies p^r(v) = p(R·B_r(v − V_r)), q^r likewise. The hubs are not copied. At V_r + B_r⁻¹(v_ij)/R the functions of copy r have the values of the base piece, and those of every other copy are as large as we like. So all (p_i^r, q_j^r, x_ij) are members. Different r use different p and q, so no pair is used twice. ∎

## 3. P or P′ in one plane: at most order n^(3/2)

**Theorem 54.3 (TWO READERS).** *Let P′ lie in one plane, P and B arbitrary. Every family of the model problem has at most 4(2·|P||P′||B|)^(1/2) + 19|B| members. The same with P and P′ exchanged.* By Theorem 54.1 the order n^(3/2) is reached.

**Proof.** Write a = |P|, a′ = |P′|, N = |B|. In this section again "highest" replaces "lowest": K(y) = highest value of y on P plus highest value on P′, D_b = {y : y·b ≥ K(y)}, D = union of the D_b.

*Step A, strict members.* If all points lie in one plane, the hull is a polygon and there are at most 2N members. Otherwise delete the hubs without members and leave out the members with p + p′ = b (at most N). Then push every b a little outwards from an inner point of the hull. Every remaining member becomes strict and survives a small general move of P, of B, and of P′ inside its plane.

*Step 0, rows.* Choose coordinates with P′ in {first coordinate = 0} and a chart y = (x₁, x₂, 1); the other chart is the same. The highest value on P′ depends on x₂ only, so the cells of P′ are horizontal strips, the **rows**, at most a′.

*Step 1, index.* Number the points of P by first coordinate, α₁ < … < α_a. On every horizontal line the cells of P appear in this order; some may be missing. Let m(b) be the number of i with α_i < b₁. On a horizontal line y·b − K has slope b₁ − α_i in cell i: it rises in the cells of index ≤ m(b) and falls in the others.

*Step 2, reach.* On a line, change-over point k (0 ≤ k ≤ a − 1) separates the cells of index ≤ k from those of index > k; if there is no cell of index ≤ k, it lies at minus infinity. Let v be a **right end** on the line: b is the only highest hub at v, y·b = K there, and D_b lies to the left. The cell of P at v has an index c > m(b). The reach is r = c − m(b) ≥ 1. The segment D_b ∩ line contains change-over point m(b), so from there to v it contains the points number m(b), …, c − 1. Just right of v all hubs are below K, so v is the right end of a component of D on the line. Different right ends have disjoint segments, and only one component can run off to the left. So on every line: the reaches of all right ends add up to at most a, and **two hubs with the same m(b) never both have a right end.** (2b) (If m(b) = a, the hub rises along the whole line and has no right end.)

*Step 3, full pieces.* D_b in the chart is a closed convex polygon, so its right side is one arc, a graph over the heights. A family has at most one member for each pair (b, row), because the row is a p′. Leave out, for both charts and both sides together: members in the two outer rows, 2N; members in a row that holds a highest or lowest point of D_b, 4N; members in a row where the visible hub changes at the border of D_b, 12N. (On the wall between the regions of two hubs the highest value on B is linear, so D meets the wall in a convex piece, with at most 2 ends; there are at most 3N such walls, each with two hubs.) Every other member lies on a piece of the right or left side of D_b that is visible and crosses its row from bottom to top: a **full piece**.

*Step 4, the lemma.* Fix a bounded row and the right side. Let M be the set of values m(b) of the hubs with a full right piece in this row; by (2b) each value belongs to one hub. For m in M let next(m) be the next larger element of M, or a if there is none. **Claim: a member of the hub with value m, on its full right piece in this row, lies in a cell of P of index c with m < c ≤ next(m).** Let l be the horizontal line through the member's point v. The hub b′ with value m′ = next(m) has a right end v′ on l too, because its piece is full. The segment D_b ∩ l up to v contains the change-over points m, …, c − 1, and D_b′ ∩ l up to v′ contains change-over point m′. The two segments are disjoint. So point m′ is not one of m, …, c − 1, and it lies to the right of them. (If two change-over points coincided because a cell is missing, or both lay at minus infinity, the segments would meet.) Hence c − 1 < m′. And c > m by Step 2.

*Step 5, sum.* Take one chart and right sides. In a row there is at most one member for each m in M, and its reach c − m is at most next(m) − m. These differences add up to at most a. So the reaches of all these members, over all rows, add up to at most a·a′. Take one hub b with k_b members. m(b) is fixed and the members have different p, so their reaches are different whole numbers ≥ 1 and add up to at least k_b(k_b + 1)/2. Hence Σ k_b² ≤ 2aa′ and Σ k_b ≤ (2Naa′)^(1/2). Two charts and two sides give the factor 4. Left out were at most 18N + N members. ∎

**Consequences (TWO READERS).** If P′ (or P) is covered by k planes, the bound is 4(2k·|P||P′||B|)^(1/2) + 19k|B| (split P′ and use Cauchy's inequality). So the count is o(n²) when k = o(n).

**Theorem 54.4, bent walls (TWO READERS).** *Let a = (1, a₂, p) for a in A, b = (0, 1, q) for b in B′ with all q in one plane, x = (1, t, w) for x in X, with one number t and t > a₂ for all a. Then strict faces {a, b, x}, no two with two common vectors, number at most 4(2|X||A||B′|)^(1/2) + 19|X|. With K different numbers t in place of one: 4(2K|X||A||B′|)^(1/2) + 19|X|.*

**Proof.** Move the plane of the q to {first coordinate = 0}. A linear function (y₁, y₂, η) that shows a face has y₂ = −H(η), H = lowest q·η, and H depends on η₂, η₃ only: rows again. With H(η) = q_j·η in row j, the face condition for x becomes w·η = K(η), K(η) = min over a of (p·η + (t − a₂)H(η)), and w′·η > K(η) for the other hubs. K is concave because t > a₂, so the regions {w·η ≤ K} are convex. Along horizontal lines the slope in the cell of a is p₁ in every row, because the q_j have first coordinate 0. The hub functions w·η are linear, so walls between hubs stay straight. Steps 0 to 5 use nothing else (with signs changed). For K values of t split X and use Cauchy's inequality. ∎

**Theorem 54.5, separating hyperplane (TWO READERS).** *Let a = (1, 0, p), b = (0, 1, q) with all q in one plane through 0, x = (1, t_x, w_x) with numbers t_x that may all differ. Suppose there are a number c and a vector l in R³ with t_x = c + l·w_x for all x, c + l·p > 0 for all p, and l·q < 1 for all q. Then the bound is again 4(2|X||A||B′|)^(1/2) + 19|X|. If K such hyperplanes cover X: 4(2K|X||A||B′|)^(1/2) + 19|X|.*

In words: it is enough that X lies in a hyperplane that has A strictly on one side and B′ strictly on the other.

**Proof.** The linear function h(v) = v₂ − c·v₁ − l·(v₃, v₄, v₅) is 0 on X, −(c + l·p) < 0 on A, and 1 − l·q > 0 on B′. Take h + τ·v₁ as second coordinate in place of v₂ (τ any number); this is an invertible linear map. Then x = (1, τ, w_x), a = (1, τ − (c + l·p), p), and b = (0, 1 − l·q, q), which after division by 1 − l·q > 0 is (0, 1, q/(1 − l·q)), still in the plane. Linear maps and positive factors keep strict faces. This is Theorem 54.4 with t = τ. For K hyperplanes split X. ∎

## 4. One flat group, everything else arbitrary

**Theorem 54.6 (THREE READERS).** *Take finitely many vectors of R⁵, X ∪ Z, in an open half-space, where X lies in a 3-dimensional subspace W (as points of 4-space: X in a plane) and W + z + z′ = R⁵ for all z ≠ z′ in Z. Let m = |Z|. Let T be a set of strict faces {x, z, z′}, x in X, z and z′ in Z, no two with the same pair {z, z′}. Choose for each face a linear function y that shows it, and let L be the number of different restrictions of these y to W, up to positive factors. Then |T| ≤ 2m·L^(1/2) + m.*

**Proof.** *One restriction.* Fix a linear function r on W with r ≥ 0 on X. The linear functions y on R⁵ with y|W = r form a plane E. For z in Z the set {y in E : y(z) ≥ 0} is a closed half-plane. Its inner normal is the image z̄ of z in the 2-dimensional space R⁵/W, so it does not depend on r. Let Π be the intersection of these half-planes. The function y of a face {x, z, z′} with y|W = r is a point of Π where exactly the sides of z and z′ are tight: a corner of Π, with the open cone N(z, z′) spanned by z̄ and z̄′ as its cone of normals. A direction inside the normal cone of a corner takes its smallest value on Π at that corner only. So for different corners these open cones are disjoint. Different faces with the same r give different corners.

*Reach.* The reach of {z, z′} is the number of z″ in Z with z̄″ inside N(z, z′). It does not depend on r. For one r the reaches of all faces of T add up to at most m.

*Count.* Let r₀ be the least whole number ≥ L^(1/2). Pairs of reach ≤ r₀ − 1: turning in the positive sense from one of the two to the other passes at most r₀ − 1 directions, so there are at most m·r₀ such pairs, each used once. Faces of reach ≥ r₀: at most m/r₀ for each r, together mL/r₀. The sum is at most 2m·L^(1/2) + m. ∎

If Z = A ∪ B and every face has one corner in each, the same count with the directions of B only gives 2(2|A||B|L)^(1/2) + 2|A|. **Reading.** If all faces at each x can be shown by functions with the same restriction to W, then L ≤ |X| and the bound has order n^(3/2). Theorem 54.2 is of this kind, so the order is reached. The number L can be as large as order n², and then the theorem says nothing.

## 5. Two walls and one uphill direction

This section holds the main tool. Setting of 1.2 and 1.3: roofs f and g, hubs with any t_x > 0 and affine w_x, one uphill direction (DIR), general position. "Point b lies east of a line W" means b = c + (s, 0) with c on W at the height of b and s > 0.

**Lemma 5.1.** *Let W be a line {p = p\*} with p, p\* in P, and q in Q. Let a, a′ be points of W ∩ Γ with f = p there, b a point of Γ with g(b) = q(b), of height between a and a′, and east of W. Let c be the point of W at the height of b. Then p(c) + t_y·q(c) − w_y(c) < 0 for every hub y.*

**Proof.** Let p′ in P with f(b) = p′(b). The affine function p′ − p is ≥ 0 at a and at a′, because f = p there. c lies on W between a and a′, so p′(c) ≥ p(c). For every y we have p′(b) + t_y·q(b) − w_y(b) = F_y(b) ≤ 0, because b lies on Γ. This affine function of the point strictly grows to the east by (DIR), so at c, which lies west of b, it is < 0. Hence p(c) + t_y·q(c) − w_y(c) ≤ p′(c) + t_y·q(c) − w_y(c) < 0. ∎

**Lemma 5.2.** *There are no five points a₁, b₁, a₂, b₂, a₃ of Γ in this order of height with a_i on W, f(a_i) = p(a_i), g(b_j) = q(b_j), and b_j east of W.*

**Proof.** Let y be the hub of a₂ and H = p + t_y·q − w_y, an affine function. Let c₁, c₂ be the points of W at the heights of b₁, b₂. By Lemma 5.1, used for (a₁, a₂) and (a₂, a₃), H(c₁) < 0 and H(c₂) < 0. a₂ lies on W between c₁ and c₂, so H(a₂) < 0. But p(a₂) = f(a₂) and q(a₂) ≥ g(a₂), so H(a₂) ≥ F_y(a₂) = 0. Contradiction. ∎

**Mirror.** Divide F_x by t_x: g + (1/t_x)·f − w_x/t_x. The curve Γ, the members and (DIR) stay the same, and f and g have changed places. So Lemma 5.2 also holds with f and g exchanged.

**Lemma 5.3 (at most 10 runs).** *Let W be an f-wall {p, p\*} and V a g-wall {q, q\*}. Run along Γ upwards. Write the letter a whenever Γ passes from the cell of p to the cell of p\* or back, and the letter b whenever it passes from the cell of q to that of q\* or back. The word obtained has at most 10 runs (blocks of equal letters).*

**Proof.** At a letter a we have f = p = p\*, at a letter b we have g = q = q\*. If one letter occurs at most once, there are at most 3 runs. Otherwise each of the lines W, V holds two points of Γ, which have different heights; so both lines are graphs over the height, and they meet at one height at most. Above that height one of them is east of the other all the time. If V is east of W, the pattern a b a b a does not occur there (Lemma 5.2); if W is east of V, the pattern b a b a b does not occur (mirror). A word with 6 runs contains both patterns. So there are at most 5 runs above and at most 5 below; at the height itself there is no letter by general position. Parallel lines: at most 5 runs in all. ∎

**Remark 5.4 (at most 8 runs; found by reader B521, written out here; ONE READER of this text).** *Lemma 5.3 holds with 8 in place of 10.* Proof. Suppose the word has at least 9 runs. Then each letter occurs at least twice, W and V meet at one height, and one of them is east of the other above that height and west of it below. (For parallel lines there are at most 5 runs.) Exchange the names if necessary, so that V is east of W above. In the proof of Lemma 5.2 only the points b₁, b₂ have to lie east of W; the points a₁, a₂, a₃ lie on W anyway. So a word a b a b a in which both b's lie above does not occur, whatever the places of the a's. In the same way b a b a b with both a's below does not occur. Number the first nine runs from below.
(i) The word starts with a, so runs 2, 4, 6, 8 are b's. If some letter of run 6 lies above, run 8 lies above too, and runs 5 to 9 give a b a b a with both b's above. Otherwise run 6 lies below, hence also runs 3 and 5, and runs 2 to 6 give b a b a b with both a's below.
(ii) The word starts with b, so runs 2, 4, 6, 8 are a's. If some letter of run 4 lies below, run 2 lies below too, and runs 1 to 5 give b a b a b with both a's below. Otherwise run 4 lies above, hence also runs 5 and 7, and runs 4 to 8 give a b a b a with both b's above.
Each case is a contradiction. ∎ With 8 runs a pair of walls serves at most 4 arcs, and the count in the next proof gives Σk² ≤ 144|P||Q|, so 24 in place of 27 in Theorems 54.7 and 54.10. We keep 27 in the statements, because three readers have read them in that form, and Lean has checked Theorem 54.10 in that form.

**Theorem 54.7 (one uphill direction; THREE READERS).** *Let (DIR) hold and let Γ have N arcs. Every family has at most 2N + 27·(|P||Q|N)^(1/2) members.*

**Proof.** Let (p₁, q₁), …, (p_m, q_m) be the members on one arc, in the order of Γ. They have the same hub, so the p_i are pairwise different and the q_i are pairwise different. Let k = ⌊(m − 1)/2⌋ (and k = 0 if m = 0), so m ≤ 2k + 2. Between two members that follow each other, Γ crosses an f-wall and a g-wall. Let 𝓕 be the set of f-walls crossed between member 1 and member k + 1, and 𝓖 the set of g-walls crossed between member k + 1 and member 2k + 1. The region {F_x ≥ 0} is convex, so an arc is part of the graph of a convex function of the height and crosses a line at most twice. Hence |𝓕| ≥ k/2 and |𝓖| ≥ k/2.

Take W in 𝓕 and V in 𝓖. Inside this arc the word of (W, V) contains a before b. If this happens for r different arcs, the word of (W, V) along all of Γ contains (ab)^r and has at least 2r runs. By Lemma 5.3, r ≤ 5. **So every pair of walls serves at most 5 arcs.**

The f-walls that Γ crosses are pairs of neighbouring cells of a division of the plane into at most |P| convex cells: at most 3|P|. The g-walls: at most 3|Q|. Sum over the arcs:

Σ k²/4 ≤ Σ |𝓕||𝓖| ≤ 5·3|P|·3|Q|, so Σ k² ≤ 180|P||Q| and Σ k ≤ (180|P||Q|N)^(1/2).

The number of members is at most 2N + 2Σk ≤ 2N + 27(|P||Q|N)^(1/2). ∎

**Theorem 54.8 (model problem with one uphill direction; THREE READERS).** *In one chart of the model problem let (DIR) hold: p₁ + p′₁ − b₁ > 0 for all p, p′, b (after a turn of the first two coordinates). Then every family has at most 4|B| + 39(|P||P′||B|)^(1/2) members with a point in this chart. For both charts together at most twice as many.*

**Proof.** Here F_x = f + g − w_x. By (DIR) the region {F_x ≥ 0} is the region on and east of the graph of a convex function γ_x of the height, and Γ is the graph of the smallest γ_x. If γ_x = γ_y at some height, then F_x = F_y = 0 at that point, so w_x = w_y there. This is a line, and it meets the graph of the convex function γ_x at most twice. The lower envelope of n functions of which any two agree at most twice has at most 2n − 1 pieces (Davenport and Schinzel). So N ≤ 2|B| − 1, and Theorem 54.7 gives the bound (27·√2 < 39). ∎

**Theorem 54.9 (any one flat group; THREE READERS).** *If one of the three sets P, P′, B lies in a plane of R³ and all three have at most n points, n ≥ 2, a family of the model problem has at most C·n^(3/2)·log n members, C an absolute constant.*

**Proof.** Take out members with b = p + p′ (at most |B|). Choose coordinates in which the plane is {first coordinate = constant}. For one chart, "uphill to the east" is the sign of p₁ + p′₁ − b₁, and one of the three numbers is constant. So the sign depends on two lists of numbers only. Remove ties between them by small moves of the points inside the flat group's plane and of the other two groups.

*P (or P′) flat.* The sign is that of β − δ, β from a list for P′ and δ from a list for B. Merge the two lists and halve the merged list again and again. Each parent block with halves "low" and "high" gives two boxes: P′ from "high" and B from "low" (all signs positive), and P′ from "low" and B from "high" (all signs negative; then west is uphill). P is used in full. Every pair (p′, b) is separated at exactly one step. Now move the points of each box slightly into general position; (DIR) and the finitely many members survive. In one step every p′ and every b is in at most one box, so by Theorem 54.8 and Cauchy's inequality one step costs at most 4|B| + 39(|P||P′||B|)^(1/2). There are at most log₂(2n) + 1 steps.

*B flat.* The lists belong to P and P′, and B is used in full in every box. Step i has at most 2^i boxes and costs at most 4·2^i|B| + 39(|P||P′||B|)^(1/2). Stop after I steps, 2^I about n^(1/2). The pairs (p, p′) not yet separated number at most |P|·(2n/2^I + 1), and each is used once.

Two charts give a factor 2. ∎

**Without an uphill direction the tool fails (EXACT examples).** There are configurations of the model problem with 5 + 8 + 9, 9 + 16 + 21 and 15 + 28 + 39 points in which the word of one f-wall and one g-wall has at least 5, 13 and 25 runs. So a constant as in Lemma 5.3 does not exist in general. And if (DIR) holds but the numbers t_x may differ, the number of arcs can be far larger than |X|: with 5 + 4 + 4, 9 + 8 + 8 and 13 + 12 + 12 functions and hubs it is 25, 113 and 265. So Theorem 54.7 alone is not enough there.

## 6. The plane problem

Now every w_x is a constant h_x, and the numbers t_x > 0 are arbitrary.

### 6.1 Signs (+)
**Signs (+)** means: in suitable linear coordinates all gradients of the p have both coordinates positive, and all gradients of the q have first coordinate positive and second coordinate negative. Then e = (1, 0) is uphill for everything, since the w_x are constant.

**Lemma 6.1 (LEAN as part of Theorem 54.10; ONE READER for the page).** *In signs (+), f strictly grows and g strictly falls along Γ upwards, and every hub has at most one arc.*

**Proof.** In a cell with gradients p, q and hub x, with G = p + t_x·q, G₁ > 0, the curve runs in direction (−G₂, G₁). The change of f is p·(−G₂, G₁) = t_x(p₂q₁ − p₁q₂) > 0, that of g is q·(−G₂, G₁) = q₂p₁ − q₁p₂ < 0. Put π(u) = min over x of (h_x − u)/t_x, a concave and strictly falling function. max F_x = 0 says g = π(f), and the hub x of a point of Γ is the one with (f, g) on side x of the graph of π. The sides follow each other in the order of u = f, and f strictly grows along Γ. So each side is used on one interval. ∎

**Theorem 54.10 (one curve; LEAN, and THREE READERS on paper).** *In signs (+) every family of the plane problem has at most 2|X| + 27(|P||Q||X|)^(1/2) members. If |P|, |Q|, |X| ≤ n, this is at most 29·n^(3/2).*

**Proof.** (DIR) holds, and N ≤ |X| by Lemma 6.1. Use Theorem 54.7. ∎

### 6.2 All signs
For a class of families that is closed under taking parts, let λ(n) be the largest size in the plane problem with |P|, |Q|, |X| ≤ n, and λ₊(n) the largest size in signs (+).

**Theorem 54.11 (sign reduction; ONE READER).** *For every whole R ≥ 2: λ(n) ≤ (2R)²·λ₊(n) + 2n²/R + 2n. So λ(n) = o(n²) if λ₊(n) = o(n²).* This holds for families of members as in 1.2, and also for families in which only every two, or only every three members fit together (section 8).

**Proof.** Take out the members with p + t_x·q constant: at most one for each hub, so at most n. (Two triples (p, q, x), (p₁, q₁, x) that fit are members under the roofs f, g made of these four functions only. If p + t_x·q is the constant h_x, then F_x = (f − p) + t_x(g − q) is 0 only where p and q are lowest, so (p₁, q₁, x) has no point. This uses that two triples fit, nothing more.) Then move all gradients a little, so that none is 0 and no two are parallel or opposite; the other members survive. Order the at most 2n gradients of P ∪ Q by their direction modulo a half-turn. Cut the circle of these directions by R lines through 0 into R blocks with at most 2n/R + 1 gradients each. *Members with p and q in one block:* each pair (p, q) is used once, so there are at most Σ|P_i||Q_i| ≤ (2n/R + 1)n. *Members with p in block i and q in another block:* let e, e′ be linear functions that vanish on the two border lines of block i. The product e·e′ has one sign on block i and the other sign on all other blocks. Split p and q further by the sign of e. This gives at most (2R)² classes. In each class, after changing the signs of e and e′ and perhaps their names, all p have e, e′ > 0 and all q have e > 0 > e′: signs (+) in the coordinates (e, e′). Parts of families are families. ∎

**Theorem 54.12 (plane problem; THREE READERS).** *If |P|, |Q|, |X| ≤ n and n ≥ 2, every family of the plane problem has at most C·n^(3/2)·log n members, C an absolute constant.* By Theorem 54.2 order n^(3/2) is reached. Whether the logarithm is needed is not known.

**Proof.** Take out the members with p + t_x·q constant (at most n), and move all gradients a little, so that none is 0 and all directions are different, also up to sign. Order the directions modulo a half-turn, and halve the list of the q's by direction again and again. At step i there are 2^(i−1) parent blocks; each is cut into two neighbouring blocks I′, I″ that hold half of its q's each. Take p from I′ and q from I″, or p from I″ and q from I′, and split P and Q by the two opposite directions: 4·2^i configurations (P_c, Q_c, X) at step i. Each lies in signs (+): the closed cones C of P_c and D of Q_c lie in two different sectors, each narrower than a half-turn, with C ∩ D = {0} and C ∩ (−D) = {0}. Two pointed closed cones of the plane that meet only in 0 are strictly separated by a line through 0. So there are linear functions d, e with d > 0 on C, d < 0 on D, and e > 0 on both; these are independent, and (e, d) are the coordinates wanted. Every p and every q lies in exactly 2 configurations of step i. By Theorem 54.10 and Cauchy's inequality step i costs at most

Σ_c (2|X| + 27(|P_c||Q_c||X|)^(1/2)) ≤ 8·2^i·|X| + 54(|P||Q||X|)^(1/2).

After step I the pairs (p, q) in a common block number at most |P|(|Q|/2^I + 1), and each is used once. With 2^I about n^(1/2) the total is at most C·n^(3/2)·log n. ∎

### 6.3 The model problem with flat B sits inside the plane problem
**Theorem 54.13 (TWO READERS).** *Let λ_B(n) be the largest family in the model problem with n points in each set and B in one plane. Then λ_B(n) ≤ 2λ(n) + 2n.* So Theorem 54.12 gives a second proof of the case "B flat" of Theorem 54.9.

**Proof.** Delete hubs without members, and leave out the members with p + p′ = b, at most n. Stretch B slightly inside its plane from an inner point, so that all remaining members become strict faces {(1, 0, p), (0, 1, p′), (1, 1, b)} with independent vectors. (If all of B lies on one line or in one point, first move it slightly inside the plane.) Translate P and B together and turn space so that all hubs have third coordinate 0, and choose the second axis of the plane of B not parallel to any difference b − (p + p′) that lies in this plane. Write b = (w₁, w₂, 0). Replace (1, 1, b) by (1, 1 + εw₁, b). For small ε > 0 all members survive. Apply the linear map that takes (x₂ − x₁)/ε away from the third coordinate of R⁵. It sends the hubs to (1, 1 + εw₁, 0, w₂, 0), adds 1/ε to p₁ and takes 1/ε from p′₁. In the chart where the coordinate of w₂ is ±1, these are hubs with t = 1 + εw₁ > 0 and a constant function ±w₂: the plane problem. By the choice of the axis every member has a point in one of the two charts, and one chart carries at least half of the family. ∎

## 7. The model problem has o(n²) members

**Theorem 54.14 (THREE READERS; rests on the grid theorem of Addendum 53, which is computer-assisted and checked in Lean, and on published theorems of Davenport and Schinzel, of Plünnecke and Ruzsa, of Freiman and Ruzsa, and of Furstenberg and Katznelson; the grid theorem itself uses the theorem of Hales and Jewett).** *For every c > 0 there is n₀ such that for n ≥ n₀ and all sets P, P′, B in R³ with at most n points each, every family of the model problem has fewer than c·n² members.*

**What this theorem rests on.** It rests on the grid theorem of Addendum 53 and on the published theorems just named. We compared the wording of these published theorems mostly through summaries, not page by page in the originals. The paper of Furstenberg and Katznelson of 1978 was opened only after the readers had finished. It states the theorem for infinite sets; we use the finite form as stated by Fox and Zhao (section 13, item FK).

There is no condition on the sets, and the proof gives no useful n₀. The proof has three steps: the members are nearly sums (7.1), so a dense family contains large complete grids (7.2), and these do not exist (7.3).

Take out the members with p + p′ = b, at most n, and move all points slightly into general position. It is enough to treat the members with a point in one chart. Choose a general direction e in the plane, turned to (1, 0). For p in P, q in P′, x in B let a_p, b_q, d_x be the first coordinates. They are all different, and never a_p + b_q = d_x. For a member m = (p, q, x) put s(m) = a_p + b_q − d_x. We treat the members with s > 0; for the others use −e.

### 7.1 Members are nearly sums
For a member m let
- D_p(m) = number of p′ in P with a_p − s < a_p′ < a_p,
- D_q(m) = number of q′ in P′ with b_q − s < b_q′ < b_q,
- D_x(m) = number of x′ in B with d_x < d_x′ < d_x + s.

**Theorem 54.15 (THREE READERS).** *For L ≥ 8, a family has at most C·(log L)·L^(−1/2)·n² members with s > 0 and max(D_p, D_q, D_x) ≥ L. C is absolute.*

**Proof.** Fix K = 2^j·L and count the members whose maximum lies in [K, 2K).

*The maximum is D_p.* Cut P, ordered by a, into blocks of k = ⌈K/2⌉ consecutive elements; there are at most 4n/K blocks. Let m have p in block A, and let θ be the smallest a in A. Fewer than k elements of A lie below p, and at least K elements of P lie in (a_p − s, a_p). So all elements of A below p lie in this interval, and θ > a_p − s = d_x − b_q. Hence a_p′ + b_q > d_x for **all** p′ in A. Merge the numbers b_q′ (all q′) and d_x′ − θ (all x′) into one ordered list. In it b_q lies above d_x − θ. Strictly between them there are at most D_q numbers b_q′, because d_x − θ ≥ d_x − a_p = b_q − s, and at most D_x numbers d_x′ − θ, because d_x < d_x′ < b_q + θ ≤ d_x + s. Together r ≤ 4K numbers. Treat r = 0 and r in [R, 2R), R = 1, 2, 4, …, separately: at most log₂(8K) + 1 classes. Cut the list into pieces of max(1, ⌊R/4⌋) consecutive numbers. Then b_q and d_x − θ lie in different pieces at bounded distance. So there is a list of pairs c = (Q_c, X_c), the q's of one piece and the x's of a lower piece, such that every member of the class is in one of the boxes A × Q_c × X_c, and each piece occurs in at most C pairs. In such a box all sums a + b − d are positive: (DIR) holds. By Theorem 54.8 it holds at most 8|X_c| + 78(k|Q_c||X_c|)^(1/2) members. The sum over c is at most C·n + C·n·K^(1/2) by Cauchy's inequality. Times the number of classes and blocks: C·(log K)·K^(−1/2)·n².

*The maximum is D_q:* the same with P and P′ exchanged.

*The maximum is D_x.* Cut B, ordered by d, into blocks A of k consecutive elements and let θ be the largest d in A. As before all elements of A above x lie in (d_x, d_x + s), so θ < a_p + b_q. Merge the numbers a_p′ and θ − b_q′. Now a_p lies above θ − b_q, and between them are at most D_p + D_q ≤ 4K numbers. The boxes are P_c × Q_c × A with pieces of max(1, ⌊R/4⌋) numbers. If R ≤ K^(1/2), use the trivial bound |P_c||Q_c| for a box (each pair is used once): the sum over c is at most C·n·max(1, R) ≤ C·n·K^(1/2). If R > K^(1/2), there are at most C·n/R boxes, and Theorem 54.8 gives at most C·(n/R)·k + C·n·K^(1/2) ≤ C·n·K^(1/2). Blocks and classes as before.

The sum over K = L, 2L, 4L, … of (log K)·K^(−1/2) is at most C·(log L)·L^(−1/2). ∎

### 7.2 Dense families contain complete grids
A **complete M × M grid** in a family: members (p_i, q_j, x_(i+j)) for 0 ≤ i, j < M, with M different p's, M different q's, and one hub for each value of i + j.

**Theorem 54.16 (THREE READERS; steps 2 and 4 to 6 were checked by hand only).** *For every c > 0 and M there is n₀ such that for n ≥ n₀ every family of the model problem with at least c·n² members contains a complete M × M grid.*

**Proof.** The numbers c₁, c₂, … > 0 depend on c only. Pad the sets with unused points so that each has n elements.

*Step 1.* One chart and one sign of s hold at least a quarter of the members, up to O(n). Say s > 0. By Theorem 54.15 there are L and a set M₁ of at least c₁n² members with s > 0 and D_p, D_q, D_x ≤ L.

*Step 2, good members.* Let z = c₁/200, T₀ = 16(L + 3)/z and T_(i+1) = 2T_i/z for i = 0, …, 4, rounded up. For each T = T₁, …, T₅ cut the ordered lists of P, P′, B into blocks of T elements. There are six ordered choices (moved corner, fixed corner). Call a member m = (p, q, x) of M₁ *good* if for each T and each choice the following holds; we write it for "p moved, q fixed": the block of p contains at least zT elements p′ below p, and at least zT above p, for which (p′, q, ·) is a member in M₁. For one T and one choice at most (2zT + 2)(n²/T + n) ≤ 3zn² members fail, for large n. (For each block and each fixed corner at most 2zT + 2 members are among the lowest or highest.) There are 30 cases, so at most 90zn² = 0.45·c₁n² members fail. Take also away the members with a corner among the first or last T₅ elements of its list, at most 6T₅n. A set M₂ of at least c₂n² members is left, c₂ = c₁/3.

*Step 3, transfer.* For a corner u let R_k(u) be the smallest r such that at least k elements of its list lie within distance r below u and at least k within distance r above u. For every m in M₂ and any two corners u, v of m:

(\*) R_(T_i)(v) ≤ 2R_(T_(i+1))(u) for i = 1, …, 4, and s(m) ≤ 2R_(T₁)(u).

Take u = p, v = x, with q fixed, and T = T_(i+1). Let p₁ < … < p_N be the elements of the block of p for which (p_l, q, x_l) is in M₁, p = p_h, and s_l the value of s. The block has length at most 2R_T(p). D_p ≤ L gives a(p_l) − s_l ≥ a(p_(l−L−1)) for l ≥ L + 2. Since d(x_l) = a(p_l) − s_l + b_q, we get d(x_l) < d(x) for l ≤ h − L − 2, and d(x_l) > d(x) for l ≥ h + L + 2, and for l ≥ L + 2 all d(x_l) lie in the interval from a(p₁) + b_q to a(p_N) + b_q. The x_l are pairwise different. As p has at least zT of the p_l on each side, at least zT − 2L − 5 ≥ zT/2 ≥ T_i elements of B lie on each side of x within 2R_T(p). This is the first part. For the second part use T = T₁: s(m) ≤ a(p) − a(p₁) ≤ 2R_(T₁)(p).

The other cases are the same: for v = q with x fixed, b(q_l) = d_x − (a(p_l) − s_l), so the order is reversed. If x is the moved corner, use D_x ≤ L and the numbers d(x_l) + s_l. If q is moved, exchange P and P′.

*Step 4, one scale.* In the graph of the pairs (p, q) of M₂ we have Σ_q deg(q)² ≥ c₂²n³. So there is a p₀ for which at least c₂²n² members (p, q, x) of M₂ have a q that is joined to p₀ in M₂. Call this set M₃. Let r = R_(T₃)(p₀). By (\*) for the member through p₀ and q: R_(T₄)(q) ≥ r/2 and R_(T₂)(q) ≤ 2r. For the other corners p, x of a member of M₃ then R_(T₅) ≥ r/4, and s ≤ 2R_(T₁)(p) ≤ 4R_(T₂)(q) ≤ 8r. An interval shorter than r/4 holds at most H = 2T₅ of the p's that occur in M₃, because the middle one of 2T₅ + 1 such points would have T₅ points on each side within less than r/4. The same for the q's and the x's.

*Step 5, whole numbers.* Cut the line into cells of length r/5 and let i(·) be the number of the cell. On M₃ we have 0 < a_p + b_q − d_x ≤ 8r, so i(p) + i(q) − i(x) takes at most 42 values. Keep the most frequent one, k. Each cell holds at most H corners of each kind; keep one of them at random. A member survives with probability at least H⁻³, so some choice keeps at least c₄n² members. Now we have sets A, B₀ of at most n whole numbers each and a set S of at least c₄n² pairs (α, β), α in A, β in B₀, such that α + β takes at most n values on S, and the member at (α, β) is (p(α), q(β), x(α + β − k)).

*Step 6a, sets with few sums (Balog, Szemerédi, Gowers).* We need A₁ ⊂ A, B₁ ⊂ B₀ with |A₁ + B₁| ≤ Cn **and** |S ∩ (A₁ × B₁)| ≥ c₅n². The usual statement does not contain the second part (it is in Theorem 3.1 of Fox and Sudakov), so here is a proof. Write c for c₄, view S as a graph between A and B₀ (padded to n elements), and let δ = c³/256. Let A₀ be the set of α with at least cn/2 neighbours. For a random β₀ let U be the set of its neighbours in A₀. Call a pair in A₀ × A₀ bad if it has fewer than δn common neighbours. The mean of |U| is at least cn/2, so the mean of |U|² is at least c²n²/4. A bad pair lies in U × U with probability at most δ. So the mean of |U|² − (c²/8δ)·(bad pairs in U) is at least c²n²/8. Fix a U with this value or more. Then |U| ≥ cn/3, and at most (8δ/c²)|U|² = (c/32)|U|² pairs of U are bad. Let A₁ be the set of α in U with at most (c/16)|U| bad partners in U; then |A₁| ≥ |U|/2. Let B₁ be the set of β with at least (c/4)|A₁| neighbours in A₁. At least (c/2)n|A₁| edges leave A₁, and at most (c/4)n|A₁| of them end outside B₁. So |B₁| ≥ cn/4 and |S ∩ (A₁ × B₁)| ≥ (c/4)n|A₁| ≥ c₅n².

For α in A₁ and β in B₁, β has at least (c/4)|A₁| ≥ (c/8)|U| neighbours α′ in A₁, at least (c/16)|U| of them no bad partner of α, and then α, α′ have at least δn common neighbours β′. So there are at least c′n² pairs (α′, β′) with (α, β′), (α′, β′), (α′, β) all in S. For each of them α + β = (α + β′) − (α′ + β′) + (α′ + β), a combination of three of the at most n sums. For fixed (α, β) the three sums determine α′ and β′. So every element of A₁ + B₁ uses at least c′n² of the at most n³ triples of sums, and |A₁ + B₁| ≤ n/c′.

*Step 6b, a box.* By the inequalities of Plünnecke and Ruzsa the union of A₁ and B₁ also has at most Cn sums. By the theorem of Freiman and Ruzsa it lies in a set {g₀ + n₁g₁ + … + n_Dg_D : 0 ≤ n_i < N_i} with bounded D and N₁⋯N_D ≤ Cn. Choose for every element one point of the box in Z^D that gives it. If two pairs (α, β) have the same sum of box points, they have the same sum α + β. So S ∩ (A₁ × B₁) becomes a set of at least c₅n² pairs of box points, that is, a fixed share of all pairs. The longest side N of the box goes to infinity with n. Fix all other coordinates of both points; by averaging, some choice leaves a subset of {1, …, N}² of density at least c₆.

*Step 6c, a square pattern (Furstenberg, Katznelson).* For large N such a subset contains {(u + it, v + jt) : 0 ≤ i, j < M} with some whole t ≥ 1. The members at these places have M different p's and M different q's. The hub depends only on the sum of the two box points, so only on i + j. This is a complete M × M grid. ∎

### 7.3 Large complete grids do not exist
**Quoted from Addendum 53 (LEAN; THREE READERS on paper, two of them for the whole chain; computer-assisted).** A *triangle* is a set T of three independent vectors of R⁴, C_T its cone. A family of triangles is *circle-free* if no two have two common corners (rays), no two *cross* (C_T ∩ C_U is the cone over the common corners), and no three *form a circle*: there are no x_i, z_i in C_(T_i) with x₁ − z₂ = x₂ − z₃ = x₃ − z₁ in which at least one of these differences x_i − z_j uses, with positive weight, a corner that T_i and T_j do not share. **There is an M such that for all vectors a_i (|i| < M), b_j, c_k (1 ≤ j, k ≤ M) of R⁴ the M² triangles {a_(j−k), b_j, c_k} are not a circle-free family.**

**Lemma 7.1 (known direction, Edelsbrunner; short proof here).** *Suppose triangles T have common heights: numbers h_v for all corners and linear functions y_T with y_T(v) = h_v for v in T and y_T(v) < h_v for all other corners. Then no two cross and no three form a circle.*

**Proof.** For z in C_U we have y_T(z) ≤ y_U(z), with < as soon as z uses a corner of U that is not in T. If z lies in C_T ∩ C_U and uses such a corner of U, then y_T(z) < y_U(z), while z in C_T gives y_U(z) ≤ y_T(z). So z uses, in U and in the same way in T, common corners only. For a circle let v be the common value of the three differences. From v = x₁ − z₂: y₁(v) ≥ y₁(x₁) − y₂(z₂) ≥ y₂(v). In the same way y₂(v) ≥ y₃(v) ≥ y₁(v). So all are equal. But if x_i or z_j uses a corner that T_i and T_j do not share, then y_i(x_i) > y_j(x_i) or y_j(z_j) > y_i(z_j), and the inequality for this pair is strict. Contradiction. (Used: the three corners of a triangle are independent, so the weights are determined, and different corners are different rays.) ∎

**Proof of Theorem 54.14.** Suppose there were c > 0 and families with at least c·n² members for arbitrarily large n. Take M from the grid theorem. By Theorem 54.16 there is a complete M × M grid (p_i, q_j, x_(i+j)) of members. Take its 4M − 1 vectors in R⁵, with the linear functions l_m that show the members: 0 on the three vectors of m, positive on the others.

Let u be the sum of the 4M − 1 vectors. Then l_m(u) > 0 for every m; scale l_m so that l_m(u) = 1. Write R⁵ = R⁴ ⊕ R·u and v = v′ + h(v)·u. Then l_m(v) = l_m(v′) + h(v), so h(v) ≥ −l_m(v′), with equality exactly at the three corners of m. With y_m = −l_m on R⁴ these are common heights in the sense of Lemma 7.1.

The three images v′ of a member are independent: if x₁p + x₂q + x₃x = c₀u, then applying l_m gives c₀ = 0, and the three vectors are independent. Different vectors v, w give different rays: in a common member by independence. Otherwise let v′ = λw′ with λ > 0; a member through v gives h(v) = y(v′) = λy(w′) < λh(w), and a member through w gives λh(w) = λy(w′) = y(v′) < h(v), a contradiction.

So the images of the M² members are triangles in R⁴, no two with two common corners (the family uses each pair once), and by Lemma 7.1 circle-free. Put b_i = p_i, c_k = q_(M−1−k), a_(i−k) = x_(i+M−1−k). The members become {a_(i−k), b_i, c_k}: a complete circle-free M × M grid. This contradicts the grid theorem. ∎

**Where the proof has no rate.** The grid theorem gives an astronomically large M, and steps 6b and 6c cost still more.

### 7.4 Few ratios
**Theorem 54.20 (TWO READERS).** *Take the setting of 1.2 with functions p, q, w_x and suppose that the t_x take K different values.*
- *(a) If (DIR) holds, a family has at most 4|X| + 39(K|P||Q||X|)^(1/2) members with a point in the chart.*
- *(b) If the p's, or the q's, or the w_x lie in one plane of R³ and |P|, |Q|, |X| ≤ n, n ≥ 2, K ≤ n, a family has at most C·K^(1/2)·n^(3/2)·log n members.*
- *(c) Suppose that for every ε > 0 there is a number K(ε) such that all but εn hubs have their t_x among K(ε) values. Then families have o(n²) members.* (This rests on Theorem 54.14.)

**Proof.** Let X_i be the hubs with the i-th value t. Deleting the other hubs keeps members, and for X_i we may replace every q by t·q: then all ratios are 1, and we have the model problem. (a) Use Theorem 54.8 for each class; by Cauchy's inequality Σ|X_i|^(1/2) ≤ (K|X|)^(1/2). (b) Multiplying by t keeps "in one plane". If the p's or the q's are flat, do the halving of Theorem 54.9 in each class and add with (a): each step costs at most 4|X| + 39(K|P||Q||X|)^(1/2). If the w_x are flat, use X_i in full and stop after J steps with 2^J about (Kn)^(1/2). Over all classes the hubs cost at most C·2^J·n, and the pairs left over at most K(2n²/2^J + n); both are at most C·K^(1/2)·n^(3/2). The remaining terms are as before. (c) Use Theorem 54.14 for each of the K(ε) classes. The other hubs carry at most εn·n members. ∎

## 8. The plane problem when only every three members fit together

Theorem 54.12 uses that all members of a family are seen under the same two roofs f and g. This section drops that. We only ask that every two and every three members fit.

**What is fixed and what is free.** Fixed are the gradients of the p's and q's and the numbers t_x. The constants of the p's and q's and the numbers h_x are free. A **triple** is (p, q, x). A set of triples **fits** if there are constants for the functions and hubs that occur in it, such that all its triples are members of the configuration made of just these functions and hubs. Members of one family always fit. For triples that share no pair, two triples fit exactly when the two triangles of 3-space do not cross, and three fit exactly when in addition they do not overlap in a circle from any viewpoint (Addendum 53; this translation is not needed below).

**Theorem 54.17 (TWO READERS).** *For every ε > 0 there is n₀ such that for n ≥ n₀ the following holds in the plane problem with at most n functions p, n functions q and n hubs. If a set of triples uses every pair (p, q), (p, x), (q, x) at most once and every three of its triples fit, it has fewer than εn² elements.* No rate.

By Theorem 54.11, whose proof uses only that parts of such sets are again such sets, it is enough to treat signs (+).

### 8.1 Moving points
In signs (+) write, after a change of coordinates, the gradient of a p as (1, β)/b and that of a q as (−1, γ)/c with b, β, c, γ > 0. For a hub put t = 1/t_x. Turn the gradients of the p's by a quarter turn, and those of the q's by a quarter turn and a change of sign:

**p = (−β, 1)/b, q = (γ, 1)/c.**

From now on p and q are these points of the open upper half-plane. The p's lie to the left of the vertical axis, the q's to the right. Directions may be taken pairwise different. We say p′ is *farther* than p if its direction is farther to the left, and q′ is farther than q if its direction is farther to the right. From left to right: far p, near p, near q, far q. A triple is written (t, p, q) and t is called its *time*.

**Two triples.** Let two triples 1, 2 be members at points v₁, v₂. Let x be the change of f from 1 to 2 (the value of p₂ at v₂ minus that of p₁ at v₁), τ the change of −g, and w the vector v₂ − v₁ after the quarter turn. Writing out p₁(v₂) ≥ p₂(v₂), p₂(v₁) ≥ p₁(v₁), the same for q, and that hub 2 is not above 0 at v₁ and hub 1 not above 0 at v₂, we get

(P) w·p₁ ≥ x ≥ w·p₂, (Q) w·q₂ ≥ τ ≥ w·q₁, (T) t₁x ≤ τ ≤ t₂x,

strict for a corner that the two triples do not share, equality for a corner that they share. Call D = (w, τ, x) *allowed for 1 → 2* if this holds. Conversely an allowed D gives fitting constants. So 1 and 2 fit exactly when some D is allowed for 1 → 2. Three triples 1, 2, 3 fit exactly when there are D₁₂ and D₂₃ allowed for 1 → 2 and 2 → 3 with D₁₂ + D₂₃ allowed for 1 → 3.

**Order.** *If t₁ < t₂, every allowed D has x > 0 and τ > 0.* By (T), (t₂ − t₁)x ≥ 0. If x = 0, then τ = 0, and (P), (Q) give w·p₁ ≥ 0 ≥ w·q₁ and w·q₂ ≥ 0 ≥ w·p₂. For w = (w₁, w₂) the first pair gives w₁ ≤ 0 and the second w₁ ≥ 0, so w₁ = 0 and then w₂ = 0. But D = 0 violates a strict inequality. So x > 0 and τ ≥ t₁x > 0.

**Lines.** For independent u, u′ let v be the vector with v·u = v·u′ = 1. A point z is *above* line(u, u′) if v·z > 1 and *below* if v·z < 1. **Fact 0.** Let u₁, u₂, u₃ have different directions in this order and u₂ = λu₁ + μu₃ with λ, μ > 0. Then λ + μ < 1 ⇔ u₂ is below line(u₁, u₃) ⇔ u₃ is above line(u₁, u₂) ⇔ u₁ is above line(u₂, u₃); the same with > and "above", "below" exchanged. (For line(u₁, u₂): v·u₃ = (1 − λ)/μ.)

**Mirror.** Reflect the plane at the vertical axis, exchange the names of the p's and q's, replace t by 1/t and exchange x and τ. Then "allowed for 1 → 2" becomes "allowed for 2 → 1". So every statement has a mirror: p and q exchanged, times in the opposite order.

Fix a set of triples as in Theorem 54.17. H_p is the set of times of the triples with corner p, and H_q likewise. Different hubs that occur have different times: for t₁ = t₂ the strict inequalities (T) would say t₁x < τ < t₁x. So for fixed p the times are all different, and for fixed q too. t(p, q) is the time of the triple with corners p and q, if there is one.

### 8.2 Facts about two triples
**Fact 1.** *Let (t, p, q) be a triple, q′ farther than q, and h in H_(q′). If h > t, then hp is above line(q, q′). If h < t, then hp is below line(q, q′).*

**Proof.** Let v belong to line(q, q′) and q = λp + μq′. Then v·p = (1 − μ)/λ. *h > t:* take D for (t, p, q) → (h, ·, q′): w·p ≥ x, w·q < τ < w·q′, τ ≤ hx. So x ≤ w·p = (w·q − μw·q′)/λ < τ·v·p. As x, τ > 0, v·p > 0 and x < hx·v·p, so v·hp > 1. *h < t:* take D for (h, ·, q′) → (t, p, q): w·p ≤ x, w·q′ < τ < w·q, τ ≥ hx. So x ≥ w·p > τ·v·p. If v·p > 0 this is ≥ hx·v·p, so v·hp < 1; if v·p ≤ 0 this is clear. ∎

**Fact 2.** *Let (t, p, q) be a triple, p′ farther than p, and h in H_(p′). If h > t, then q is below line(hp′, hp). If h < t, then q is above it.*

**Proof.** p = λp′ + μq. *h > t:* w·p > x > w·p′ and w·q ≤ τ ≤ hx, so x < λx + μhx, and (1 − λ)/(μh) < 1. This number is v·q for the vector v of line(hp′, hp). *h < t:* all signs turned. ∎

**In time.** "τp is above line(q, q′)" stays true when τ grows. "q is above line(τp′, τp)" stays true when τ falls.

From now on p′ is farther than p, q′ is farther than q, and

**e = t(p, q), A = t(p′, q), B = t(p, q′), O = t(p′, q′).**

**Lemma N.** *Let (p, q), (p′, q), (p, q′) belong to triples.*
- *(N2) There are no h in H_(q′), g in H_(p′) with e < h ≤ g < B and h < A.*
- *(N1) There are no g in H_(p′), h in H_(q′) with B < g ≤ h < e and A < h.*

**Proof.** (N2) hp is above line(q, q′) (Fact 1, h > e). hp′ is below it (Fact 1 for (A, p′, q), h < A). q′ is above line(gp′, gp) (Fact 2 for (B, p, q′), g < B), so also above line(hp′, hp), because h ≤ g. Write hp = λhp′ + μq′ and let v belong to line(q, q′): 1 < v·hp = λ(v·hp′) + μ < λ + μ. By Fact 0 q′ is below line(hp′, hp). Contradiction. (N1) All signs turned: hp below, hp′ above, q′ below line(gp′, gp) and so below line(hp′, hp). ∎

**Lemma M.** *(Columns) Let q₁, q₂ both be nearer than q″, let p₁, p₂ be two p's, and let all four pairs belong to triples. There are no h, h′ in H_(q″) with t(p₁, q₁) < h < t(p₁, q₂) and t(p₂, q₂) < h′ < t(p₂, q₁). (Rows) The mirror: for p₁, p₂ nearer than p″ there are no h, h′ in H_(p″) with t(p₁, q₁) < h < t(p₂, q₁) and t(p₂, q₂) < h′ < t(p₁, q₂).*

**Proof.** Let v_i belong to line(q_i, q″). By Fact 1, h·v₁·p₁ > 1 > h·v₂·p₁, so (v₁ − v₂)·p₁ > 0; and h′·v₂·p₂ > 1 > h′·v₁·p₂, so (v₁ − v₂)·p₂ < 0. But (v₁ − v₂)·q″ = 0, and all p's lie strictly on one side of the line through 0 and q″. ∎

### 8.3 Three triples
**Lemma V.** *Let all four pairs belong to triples and A < O < e < a < B, with a in H_(p′) and triple (a, p′, q\*). Then (O, p′, q′), (e, p, q), (a, p′, q\*) do not fit.*
**Lemma W.** *Let all four pairs belong to triples and B < a < e < O < A, with a in H_(p′) and triple (a, p′, q\*). Then (a, p′, q\*), (e, p, q), (O, p′, q′) do not fit.*
**Lemma V′.** *A < h < e < O < B, h in H_(q′) with triple (h, p\*, q′): then it, (e, p, q) and (O, p′, q′) do not fit.*
**Lemma W′.** *B < O < e < h < A, h in H_(q′) with triple (h, p\*, q′): then (O, p′, q′), (e, p, q) and it do not fit.*

**Proof of V and W.** q\* ≠ q′, because a and O are different times of the same p′. Write p = λp′ + μq′ and q = σp′ + ρq′ with positive numbers, and

S(D) = λ(w·p′ − x) + μ(w·q′ − τ) = w·p − λx − μτ.

Taking p′ out: p = (λ/σ)q + νq′ with ν = μ − λρ/σ, and ν < 0 because p lies outside the cone of q and q′. Let v belong to line(q, q′); then v·p′ = (1 − ρ)/σ.

*V.* (a) O·p′ is above line(q, q′): Fact 1 for (A, p′, q), O in H_(q′), O > A. So O·v·p′ > 1. (b) q′ is above line(ap′, ap): Fact 2 for (B, p, q′), a in H_(p′), a < B. By Fact 0, λ + μa < 1. Suppose D₁₂, D₂₃ and D₁₃ = D₁₂ + D₂₃ are allowed.
- D₁₂, from (O, p′, q′) to (e, p, q): w·q ≥ τ ≥ w·q′ and τ ≥ Ox. So S = (λ/σ)w·q + νw·q′ − λx − μτ ≥ (λ/σ + ν − μ)τ − λx = λ(v·p′·τ − x) ≥ λx(O·v·p′ − 1) ≥ 0.
- D₂₃, from (e, p, q) to (a, p′, q\*): w·p ≥ x and τ ≤ ax. So S ≥ x(1 − λ − μa) ≥ 0.
- D₁₃: p′ is shared, so w·p′ = x; and w·q′ < τ, strictly because q′ ≠ q\*. So S < 0.

S is linear in D, a contradiction.

*W.* (a) O·p′ is below line(q, q′) (Fact 1 for (A, p′, q), O < A). (b) q′ is below line(ap′, ap) (Fact 2 for (B, p, q′), a > B), so λ + μa > 1.
- D₁₂, from (a, p′, q\*) to (e, p, q): w·p ≤ x, τ ≥ ax. S ≤ x(1 − λ − μa) ≤ 0.
- D₂₃, from (e, p, q) to (O, p′, q′): w·q ≤ τ ≤ w·q′, τ ≤ Ox. S ≤ λ(v·p′·τ − x) ≤ 0 (clear if v·p′ ≤ 0; otherwise it is ≤ λx(O·v·p′ − 1) ≤ 0).
- D₁₃: w·p′ = x and w·q′ > τ. S > 0. Contradiction. ∎

**Proof of V′ and W′.** Let S′ = w·q − ρτ − σx = σ(w·p′ − x) + ρ(w·q′ − τ). *V′.* From (B, p, q′) and O in H_(p′), O < B: λ + μO < 1. From (A, p′, q) and h in H_(q′), h > A: h(1 − ρ) > σ. D₁₂, from (h, p\*, q′) to (e, p, q): w·q ≥ τ ≥ hx, so S′ ≥ τ(1 − ρ − σ/h) ≥ 0. D₂₃, from (e, p, q) to (O, p′, q′): q = (ρ/μ)p + ν′p′ with ν′ = σ − λρ/μ < 0, and w·p ≥ x ≥ w·p′, τ ≤ Ox, so S′ ≥ ρx((1 − λ)/μ − O) ≥ 0. D₁₃ shares q′: S′ = σ(w·p′ − x) < 0. Contradiction. *W′:* all signs turned. ∎

### 8.4 A 3 × 3 table that cannot exist
Take p, p′, p″ and q, q′, q″ from near to far, such that all pairs belong to triples and e, A, B, O are different. "u hits (s, s′)" means that H_u has a time strictly between s and s′.

| case | hits that are used | contradiction |
|---|---|---|
| e < A, B | in (e, min(A, B)): h in H_(q′) and a later g in H_(p′) | N2 |
| A, B < e | in (max(A, B), e): g in H_(p′) and a later h in H_(q′) | N1 |
| A < e < B, O < A | q″ hits (e, B) and (O, A) | M, columns |
| A < e < B, A < O < e | p′ hits (e, B) | V |
| A < e < B, e < O < B | q′ hits (A, e) | V′ |
| A < e < B, O > B | p″ hits (A, e) and (B, O) | M, rows |
| B < e < A, O < B | p″ hits (e, A) and (O, B) | M, rows |
| B < e < A, B < O < e | q′ hits (e, A) | W′ |
| B < e < A, e < O < A | p′ hits (B, e) | W |
| B < e < A, O > A | q″ hits (B, e) and (A, O) | M, columns |

These are all orders of four different numbers. **So Theorem 54.17 follows if every set of εn² triples, n large, contains such a table together with the hits of its row.**

### 8.5 Dense sets contain the table
Suppose there are ε > 0 and, for infinitely many n, sets as in Theorem 54.17 with at least εn² triples in signs (+). Fill up so that all three groups have exactly n elements. We pass to a limit. (We use Loeb measures on an ultraproduct; the only facts used are that the counting measures become probability measures, that Fubini's theorem holds for them (Keisler), and that statements about finitely many elements carry over.) P, Q and the ordered set T of times become sets with probability measures; G ⊂ P × Q is the set of pairs that belong to a triple, of measure ≥ ε; t : G → T is one-to-one on each row and each column. Let θ(p, q) in [0, 1] be the standard part of (rank of t(p, q))/n. All statements of 8.2 to 8.4 hold in the limit.

**Activity.** For an interval I the share of q with (p, q) in G and θ(p, q) in I equals the share of times of H_p in I, so it is at most |I|. So for almost every p the times of row p have a density f(p, ·) ≤ 1 on [0, 1], and f can be chosen measurable. Let 𝐀 = {(p, τ) : f(p, τ) > 0} with sections 𝐀_p, and 𝐁 in the same way for the columns. If |𝐀_p ∩ I| > 0, then H_p has times in I. For a random (p, q) in G the point (p, θ(p, q)) lies in 𝐀 almost surely, and what holds at almost all points of 𝐀 holds there almost surely. The same for (q, θ(p, q)) and 𝐁.

**Cells.** There are finer and finer finite partitions of P such that 𝐀 is measurable for the σ-algebra they generate together with the Borel sets of [0, 1]. Let C_m(p) be the cell of p in the m-th partition, and D_m(q) in the same way for Q.

**Lemma D.** *For almost all (p, τ) in 𝐀 and every η > 0 there are ρ > 0 and m₀ such that for all m ≥ m₀ and all intervals I with τ in I (also as an end point), 0 < |I| ≤ ρ: (1) |𝐀_p ∩ I| > (1 − η)|I|; (2) all p° in C_m(p) except a share of at most η satisfy |𝐀_(p°) ∩ I| > (1 − η)|I|.*

**Proof.** (1) is Lebesgue's density theorem. (2) By Markov's inequality it is enough that the average of 1 − 1_𝐀 over C_m(p) × I tends to 0 when m → ∞ and |I| → 0 independently of each other. For g in L² let M\*g(p, τ) be the supremum of the averages of |g| over all C_m(p) × I with τ in I. Then M\*g ≤ M₁(M₂g), where M₂ is the Hardy-Littlewood maximal function in τ and M₁ the maximal function of the martingale of the partitions in p. Both are bounded on L² (Hardy, Littlewood; Doob). For finite sums of functions 1_cell(p)·φ(τ) with φ continuous the averages converge everywhere, and these functions are dense in L². The usual argument gives convergence almost everywhere. ∎

**Choice.** Let η < ¼ be small, fixed at the end. By Lemma D and its mirror there are one ρ and one m such that all (p, q) in G outside a set *Bad* of measure ≤ η satisfy (1) and (2) at (p, θ(p, q)) and the mirror statements at (q, θ(p, q)), for this m and all |I| ≤ ρ.

**Sampling.** Choose a cell C of P and a cell D of Q at random with probabilities equal to their measures, then p₁, p₂, p₃ uniformly in C and q₁, q₂, q₃ uniformly in D, all independent. Each (p_i, q_j) is uniform in P × Q.
1. All nine pairs lie in G with probability at least ε⁹. (For cells in which G has density d the probability is at least d⁹ by Hölder's inequality used twice, and the mean of d is at least ε.)
2. Almost surely the nine times θ(p_i, q_j) are pairwise different. (Of two different pairs one has a corner that the other does not have; with everything else fixed its time has a density.)
3. Some (p_i, q_j) lies in Bad: probability at most 9η.
4. Let (p_i, q_j) be in G and not in Bad, τ = θ(p_i, q_j), i° ≠ i, and let I be an interval with end point τ, |I| ≤ ρ, that depends only on sampled corners other than p_(i°). Then |𝐀_(p_(i°)) ∩ I| ≤ (1 − η)|I| has probability at most η, because p_(i°) is independent of the other corners, given the cells. The same with p's and q's exchanged. We use this for the intervals of length min(ρ, |τ − τ′|) from τ towards another time τ′ of the table. There are at most c₀ choices, c₀ an absolute number. The bound is taken over all choices of indices before it is known which corner is near and which is far.

So with probability at least ε⁹ − (9 + c₀)η > 0 all nine pairs lie in G, the times differ, no pair is Bad and none of the events in 4 occurs. Fix such a choice and order it from near to far: p, p′, p″ and q, q′, q″.

**The hits.** J always has length min(ρ, length of the interval in question).
- *Row 1 of the table, A < B:* J = part of (e, A) next to A. For p′ use (1) at the pair (p′, q). For q′ use (2) at (q, A), with base q; J depends on p, p′, q only. So |𝐀_(p′) ∩ 𝐁_(q′) ∩ J| ≥ (1 − 2η)|J| > 0. Take a density point σ of this set inside J: H_(q′) has a time h just below σ, and H_(p′) a time g just above σ, both in J. *B < A:* J = part of (e, B) next to B; for q′ use (1) at (p, q′), for p′ use (2) at (p, B); J depends on p, q, q′ only.
- *Row 2:* the same with the part of (max(A, B), e) next to the maximum, and g below, h above σ.
- *V:* p′ in (e, B): part next to e, (2) at (p, e); J depends on p, q, q′. *W:* p′ in (B, e), the same. *V′, W′:* q′ in (A, e) or (e, A): part next to e, (2) at (q, e); J depends on p, p′, q.
- *M, columns:* q″ in (e, B) or (B, e): next to e, (2) at (q, e); J depends on p, q, q′. q″ in (O, A) or (A, O): next to A, (2) at (q, A); J depends on p′, q, q′.
- *M, rows:* p″ in (A, e) or (e, A): next to e, (2) at (p, e); J depends on p, p′, q. p″ in (B, O) or (O, B): next to B, (2) at (p, B); J depends on p, p′, q′.

Different standard times have their triples in the same strict order. So one row of the table applies, a contradiction. ∎

**Where the common line of the hubs is used.** Everything in 8.2 rests on one time for each hub, that is, on the hubs lying on one line. Nothing is claimed here for hubs in other positions.

## 9. Tracks
In the plane problem a **K × R track** is a set of KR members (p_k, q_(k+x), x), 0 ≤ k < K, 0 ≤ x < R, with K functions p, K + R − 1 functions q and R hubs. It uses each pair once, so it is a family. The non-convex spheres of [Addendum 52](../n4-straight-spheres/README.md) contain this pattern for all K and R. No order of the numbers t_x is assumed.

**Theorem 54.18 (law for tracks; ONE READER besides the finder).** *Either full K × R tracks exist for all K and R, or the largest part of an m × m track that can consist of members has only o(m²) elements.*

The same holds inside signs (+).

**Proof.** Deleting unused functions and hubs keeps members and signs. Suppose for some δ > 0 and arbitrarily large m there are m functions p, 2m − 1 functions q and m hubs for which the triple (p_k, q_(k+x), x) is a member at all places (k, x) of a set S of at least δm² places. Let K and R be given. By the theorem of Furstenberg and Katznelson S contains, for m large, all places (k₀ + dk, x₀ + dx), 0 ≤ k < K, 0 ≤ x < R, for some d ≥ 1. Put p′_k = p_(k₀+dk), x′_x = hub x₀ + dx, and q′_j = q_(k₀+x₀+dj). The member at (k₀ + dk, x₀ + dx) uses the function q with index k₀ + x₀ + d(k + x), which is q′_(k+x). This is a full K × R track. ∎

**Which of the two holds.** The second one, for any signs: a part of an m × m track that consists of members is a family with |P| = |X| = m and |Q| = 2m − 1, so by Theorem 54.12 it has at most C·m^(3/2)·log m elements (m ≥ 2). (A full track is also a complete grid in the sense of Addendum 53, with p's and hubs counted from 1, b_j = hub j and c_i = p_(M+1−i).) In signs (+) Theorem 54.10 gives a constant: with |P| = |X| = m and |Q| = 2m − 1 a part of an m × m track has at most 2m + 39·m^(3/2) members.

An explicit small size:

**Theorem 54.19 (computer-assisted; TWO READERS, each with own programs).** *In signs (+) there is no full 4 × 3 track (four functions p, three hubs), for any numbers and any order of the hubs and of the gradients. Already the ten members (p_k, q_(k+x), x) with 1 ≤ k + x ≤ 4 contradict each other. The largest part of a 4 × 3 track that can consist of members has exactly 11 elements.*

**Proof.** *Step 1, rays.* Give a function p with gradient (p′, p″) the vector (p′, p″, −1, 0), a function q the vector (q′, q″, 0, −1), a hub (0, 0, −1, −t_x) in R⁴, and to each a height: the constant of p, the constant of q, h_x. Let E₁ = (1,0,0,0), E₂ = (0,1,0,0), E₃ = (0,0,−1,0), E₄ = (0,0,0,−1). For a member m = (p, q, x) with point v put y_m = (v, f(v), g(v)). Then y_m·r + h_r = 0 for the three vectors r of m and > 0 for all others.

*Step 2, general position.* The numbers p′, p″, q′, q″, t may be moved a little. So all 4 × 4 determinants of these vectors and the E_i that do not vanish identically are not 0. Those that vanish identically are: four vectors among the p's, E₁, E₂, E₃; four among the q's, E₁, E₂, E₄; and three or more among the hubs, E₃, E₄.

*Step 3, sign rules.* (S) For all vectors, det[abcd]·det[abef] − det[abce]·det[abdf] + det[abcf]·det[abde] = 0, so the three terms are not all ≥ 0 or all ≤ 0 unless all are 0. (+) A determinant with three or four of the E_i is up to a fixed sign one coordinate of one vector, so signs (+) and t > 0 fix its sign.

*Step 4, member rules.* Take six of the vectors, E, and numbers D₁, …, D_n (n = 2 or 3) on E with Σ_r D_i(r)·r = 0 for each i and D₁ + … + D_n = 0. Suppose there are members m₁, …, m_n with D_i(r) ≥ 0 for all r in E outside m_i, and one of these numbers is > 0. Then they are not all members, since

0 = Σ_i y_(m_i)·(Σ_r D_i(r)·r) + Σ_r h_r(Σ_i D_i(r)) = Σ_i Σ_r D_i(r)(y_(m_i)·r + h_r) > 0.

The D used are the dependencies of five of the six vectors that Cramer's rule gives: D^s(r) = ± det(E without s and r). For n = 2 take D^s and −D^s. For n = 3 take D^s₁, D^s₂, D^s₃ with positive factors and signs for which their sum is 0; there is one linear identity between the three, with determinants as coefficients. (If one of the coefficients is 0, the rule for the other two applies.) Every use of the rule is a condition on signs of determinants, one clause.

*Step 5, computer.* For the ten members and their 11 vectors, 680 determinants occur. The conditions are given by a list of 1,427 clauses: 1,182 from 1,018 identities (S), and 245 member rules (106 with two and 139 with three members) on 87 sets of six vectors. No assignment of signs satisfies them. The solvers cadical, glucose4 and minisat22 agree. For all twelve members the full list has 2,057 unknown signs, 2,114,936 clauses (S) and 77,368 member clauses; cadical 1.5.3 and glucose4 find it contradictory. Two readers wrote their own programs from this text and got the same result. No proof file for an outside checker was made.

*Size 11.* Deleting one member leaves 11, and examples with 11 members in signs (+) exist (all conditions checked with fractions). ∎

**Nearby facts (EXACT examples).** In signs (+) a full 3 × 3 track exists (four programs), and 11 of the 12 members of a 3 × 4 track. Outside signs (+) full 3 × 4 and 4 × 3 tracks exist.

## 10. Beyond the model problem: free ratios and bent walls

This section goes from the model problem towards the general position. Two things change there: every hub may have its own ratio, and the walls may bend. **Every theorem below says whether it needs one common uphill direction.** Theorems 54.21 (a), 54.23, 54.25 and the remark on ratios of negative sign need one direction for all triples; 54.21 (b) needs one for each value of b₁. Theorems 54.31 and 54.32 need one direction for all triples too. Theorems 54.22, 54.24, 54.26 to 54.30 and 54.33 to 54.37 do without it, but then they say less or have another condition.

### 10.1 Setting
Three groups of vectors of R⁵ with at most n elements each, p, q, w in R³:

a = (1, a₂, p), b = (0, 1, q), x = (1, t_x, w_x), with **s_ax := t_x − a₂ > 0 for all a and x.**

The x are the hubs, t_x is the *ratio* of the hub. If all a₂ = 0, this is the setting of 1.2 ("straight walls"). A member is a strict face {a, b, x}; a family uses no pair of vectors twice. A linear function (y₁, y₂, v, 1) that shows a member with point v has y₂ = −g(v) and y₁ = −f(v), where

g = min of the q, f = min over a of (p − a₂·g), F_x = f + t_x·g − w_x.

So again F_x(v) = 0 and F_y(v) < 0 for all other hubs y. Since s_ax > 0,

(10.1) F_x = min over a and q of L_aqx, L_aqx = p + s_ax·q − w_x.

So F_x is a minimum of affine functions. It is concave, although f need not be. The cells C_q = {g = q} are convex. The set where f = p − a₂·g, the cell of a, need not be convex: its walls bend wherever they cross a g-wall. The other chart (v, −1) has the same gradients; it costs a factor 2.

**The uphill condition (DIR).** *There is one direction e with e·grad(p + s_ax·q − w_x) > 0 for all a, all b and all x.* For straight walls this is (DIR) of 1.3. Under (DIR) we say "uphill" for the direction e and "height" for the coordinate across e; e is turned a little so that no g-wall and no f-wall is parallel to it. All F_x strictly grow uphill, so {F_x ≥ 0} is the convex region on and above a graph over the height, and Γ = {max F_x = 0} is a graph over the height.

**General position.** Under (DIR) the three vectors of a member are independent: else x = a + s_ax·b, and L_aqx would be 0 everywhere. So members survive small moves of all p, q, w (with a₂ and t_x kept), and so does (DIR), which is finitely many strict inequalities. So we may assume, besides 1.2, that all numbers e·grad q are different, that no two of the functions k_ax = (w_x − p)/s_ax are equal, and that no q agrees with two of them on a whole line. Theorems 54.22 and 54.24 do not assume (DIR); there members with dependent vectors are treated first, and (DIR) is used only inside boxes, with e or −e. We choose one point of Γ for each member, at different heights and outside all the finitely many lines and curves that occur below, except those it must lie on.

### 10.2 One side bent, one direction uphill
**Theorem 54.21 (TWO READERS: B500, B501).** *Let a₂ be arbitrary.*
- *(a) Let (DIR) hold. If Γ has N arcs in a chart, a family has at most N + 10(|P||Q|N)^(1/2) members there. If all t_x are equal, N ≤ 2|X| − 1, so a family has at most C·n^(3/2) members, however many different a₂ occur.*
- *(b) Let b = (b₁, 1, q) and x = (c₁, c₂, w), with b₁ taking at most K values and c₂/c₁ at most K′ values, K, K′ ≤ n, c₁ > 0, c₁ − c₂b₁ > 0, 1 − a₂b₁ > 0. Suppose that c₂ > a₂c₁ for all a, x, and that for each value β of b₁ there is a direction e = e(β) with e·grad(p/(1 − a₂β) + s·q − w/(c₁ − c₂β)) > 0 for all a, all x and all b with b₁ = β, where s = c₂/(c₁ − c₂β) − a₂/(1 − a₂β), which is > 0. (This is (DIR) for the new vectors in the proof, one class at a time.) Then a family has at most C·(KK′)^(1/2)·n^(3/2) members.*

Here |P| is the number of vectors a.

**Lemma 10.1.** *Let (DIR) hold, G a g-wall line {q = q\*}, a one vector of the first group. There are no points u₁, z₁, u₂, z₂, u₃ of Γ in this order of height with u_i on G, g(u_i) = q(u_i), and z_j uphill of G in the cell of a.*

**Proof.** Let c_j be the point of G at the height of z_j, q_j′ = g at z_j, y the hub of u₂. As q ≤ q_j′ at u_j and u_(j+1), also q ≤ q_j′ at c_j. Since z_j is in the cell of a, L_(a,q_j′,y)(z_j) = F_y(z_j) ≤ 0. c_j lies downhill of z_j, so L_(a,q_j′,y)(c_j) < 0, and with s_ay > 0 also L_aqy(c_j) < 0. On G the function L_aqy is affine and u₂ lies between c₁ and c₂, so L_aqy(u₂) < 0. But L_aqy ≥ F_y, and F_y(u₂) = 0. ∎ (The bend is never used, only L_aqy ≥ F_y.)

**Proof of (a).** Let z₁, …, z_r be the members on one arc, in order. Their a's differ and their b's differ. Between z_i and z_(i+1) the arc leaves the cell of the q of z_i at a point u_i on a wall G_i. The arc is the graph of a convex function, so the arc minus G_i is convex and 0 at u_i: it is ≥ 0 on at least one whole side of u_i. So at least min(i, r − i) of the z_j are uphill of G_i. The sum over i is ⌊r²/4⌋. A line meets the arc at most twice, so the arc yields at least ⌊r²/4⌋/2 ≥ (r² − 1)/8 different pairs (wall, a). If five arcs gave the same pair, we could take a point u from the first, third and fifth and a point z from the second and fourth, against Lemma 10.1. So each pair serves at most 4 arcs. There are at most 3|Q| g-walls. Hence Σ(r_k² − 1) ≤ 96|P||Q|, and Σr_k ≤ N + (96|P||Q|N)^(1/2). *Equal t:* F_x = F_y forces w_x = w_y, a line, on which the concave F_x has at most two zeros. So two hubs do not alternate x, y, x, y, and N ≤ 2|X| − 1 (Davenport and Schinzel, as in 54.8). ∎

**Proof of (b).** Take one value b₁ = β and let y₂ + βy₁ be the new second coordinate of the functions. The vectors become a → (1 − a₂β, a₂, p), b → (0, 1, q), x → (c₁ − c₂β, c₂, w). Divide a and x by their positive first entries. This is the setting of 10.1, and it has at most K′ ratios. Split X by the ratio and use (a) in each class; the bounds add up to at most C(Kn + (KK′)^(1/2)·n^(3/2)) by Cauchy's inequality, and Kn ≤ K^(1/2)·n^(3/2). ∎

**Free ratios of negative sign.** If all a₂ = b₁ = 0 and all t_x < 0, exchange the names of the first group and the hubs: X with its free second entries t_x becomes the first group, and P becomes the hub group with the one ratio 0. Then s = −t_x > 0, and (DIR) for the new names is (DIR) for the old names with −e. So under (DIR), meant as e·grad(p + t_x·q − w_x) > 0 with these t_x < 0, the bound is C·n^(3/2). Here the hubs (c₁, c₂, w) have c₁ > 0 > c₂. If c₁ < 0 < c₂, exchange the first two coordinates; then P and Q change places, x is scaled to c₂ = 1, and Q becomes the hub group. (Read by B500 and B501.)

**Theorem 54.22 (no uphill condition; TWO READERS: B500, B501).** *Let all t_x = 1 and a₂ < 1, and let e be any direction. Put a_p = e·grad p, b_q = e·grad q, d_x = e·grad w_x, s_a = 1 − a₂. For every power of two M ≤ n all but C·n²/M^(1/2) members (a, b, x) of a family have the following property: the line d = a_p + s_a·b in the (b, d)-plane meets the closed box of M × M ranks that contains (b_q, d_x).* No uphill direction is assumed; C is absolute.

(Boxes: for m a power of 2 the numbers b_q, and also the d_x, are cut in order into blocks of m; the closed box of two blocks is the smallest rectangle that contains all their points. Ties are broken by a small move.)

**Proof.** Members with dependent vectors have d_x = a_p + s_a·b_q, so they have the property. The others survive a small move, and an exceptional member stays exceptional, because its line misses a closed box. We may take n as a power of 2 (else take the next one; some blocks are then not full). A rising line meets at most 2n/m boxes of size m. For an exceptional member take the largest m ≥ M for which the line of a misses the box of the member. Then m = n, or the box of size 2m is met by the line. For a box let A_box be the set of a whose line misses it while the box of size 2m is met; the sum of |A_box| over the boxes of size m is at most 4n·(2n/2m) = 4n²/m. For the a in A_box the number a_p + s_a·b − d has one sign on the closed box. So for the b, x of the box and the a with sign +, or with sign −, (DIR) holds with e, or with −e, and Theorem 54.21 (a) gives at most C(m + m·|A_box|^(1/2)) members. There are (n/m)² boxes. By Cauchy's inequality the sum is at most C(n²/m + n²/m^(1/2)). (For m = n it is at most C·n^(3/2).) Add over m = M, 2M, 4M, …. ∎

### 10.3 Free ratios, straight walls
**Theorem 54.23 (TWO READERS: B502, B503; each also read a second, separate proof of o(n²)).** *Let all a₂ = 0 and let the ratios t_x > 0 be arbitrary. Suppose that one direction is uphill for all triples: e·grad(p + t_x·q − w_x) > 0 for all p, q, x. Then every family has at most C·n^(2 − 1/61) members.*

The number of arcs can be far larger than the number of hubs here (examples at the end of section 5: 25, 113 and 265 arcs with 4, 8 and 12 hubs), so arcs are not counted. The proof uses Lemma 5.3 (at most 10 runs; it holds for any t_x) and:

**Lemma 10.2.** *Under the hypothesis of 54.23 let V = {q = q\*} be a g-wall line, z and z′ two points of Γ with the same hub x, strictly downhill of V, and c a point of Γ on V with g(c) = q(c). Then the height of c is not between those of z and z′. The same for f-walls.*

**Proof.** h = f + t_x·q − w_x is concave and h ≥ F_x. Let z₀, z₀′ be the points of V at the heights of z, z′. By (DIR) h > h(z) ≥ F_x(z) = 0 at z₀, and also at z₀′. If c were between them, h(c) > 0. But h(c) = F_x(c) ≤ 0. For f-walls use p + t_x·g − w_x. ∎

**Proof of 54.23.** Consider one chart and put ε = 1/130. Suppose there are c·n² members; we show c ≤ C·n^(−1/61). Leave out the members in the last f-cell and in the last g-cell that Γ visits, at most 2n. With the fewer than M^10 < cn/2 members left out in (d), at least c·n²/2 members remain if c ≥ 5/n and n ≥ 5; otherwise there is nothing to show. For a member z let W(z) and V(z) be the walls, as pairs {p, p\*} and {q, q\*}, through which Γ next leaves the f-cell and the g-cell of z. Walls are borders of convex cells of a plane map, at most 3n of each kind. As a family uses each pair once, a pair (W, V) belongs to at most 4 members, and (x, W) and (x, V) to at most 2.

Cut Γ into R parts (stretches of heights) with equally many members, m each, where m ≥ c·n²/(2R) and m > n. A cell holds at most n members. So *if V = V(z) with z in part r, Γ crosses V after z and before the end of part r + 1* (up to the end of Γ for the last part). We say that V **occurs in r**. The same for W. Let W_r and V_r be the numbers of f-walls and g-walls that occur in r.

*(a) ΣW_rV_r ≤ 171n².* If W and V occur together in 20 parts, take every second of them. That gives 10 disjoint stretches, each with a crossing of W and one of V, so at least 11 runs, against Lemma 5.3. So a pair occurs together in at most 19 parts.

*(b) Low pairs.* Call (x, V) low in r if V occurs in r and x has a member in r strictly downhill of V. This happens for at most 3 parts: if it happens for r₁ < r₂ < r₃ < r₄, the crossing that belongs to r₂ lies after r₁ and before the end of r₂ + 1 ≤ r₃, so between two points of x downhill of V, against Lemma 10.2. So there are at most 9n² low pairs in all, and as many for f-walls.

*(c) For all but a share 4ε of the parts, c₁·n/√R ≤ W_r, V_r ≤ C₁·n/√R, where c₁ = cε/300, C₁ = 171/(εc₁).* Suppose W_r < c₁·n/√R for a share ≥ ε of the parts. If V occurs in r, and r is not among the first two and not the last part in which V occurs, then Γ crosses V before r and after r. A wall is one segment, so it then contains points at all heights of r: it **spans** r. So all walls together have at most 9n occurrences without spanning. In at least εR/2 of our parts there are at most 18n/(εR) of them. Take such a part r. Members with V(z) not spanning number at most 4·18n/(εR)·W_r ≤ m/2. The spanning walls do not cross each other, so they are stacked over all heights of r. The cell of z is convex and has V(z) on its border, so no other spanning wall lies between z and V(z), and z is downhill of all spanning walls stacked above V(z). Put k = m/(32W_r) (this is large). Members whose V(z) is one of the top 2k spanning walls number at most 8kW_r = m/4. So at least m/4 members lie downhill of at least k walls that occur in r. A hub has at most 2W_r members in r. So these members have at least m/(8W_r) different hubs, and r has at least m²/(256W_r²) ≥ c²n²/(1024c₁²R) low pairs. Over εR/2 parts this is more than 9n², against (b). The same with f and g exchanged. So the lower bounds fail for a share of at most 2ε. Where they hold, W_r > C₁·n/√R means W_rV_r > 171n²/(εR), which by (a) happens for a share of at most ε; the same for V_r.

*(d) Ten scales.* Let M be a whole number with √M ≥ 16C₁²/(cε²) and M^10 < cn/2; leave out fewer than M^10 members so that everything divides. Cut Γ into R = M^i parts for i = 0, 1, …, 10, each cutting refining the one before. Let J be a part at level i and r ⊂ J a part at level i + 1. Let F_r be the number of f-walls W such that r is among the first two parts of J in which W occurs. The sum of F_r over the r in J is at most 2W_J. If J is as in (c), then F_r ≤ 2C₁·n/(εM√R) for all but a share ε of the r in J. If r is as in (c) too, the members z of r with W(z) counted in F_r number at most 4F_r·V_r ≤ 8C₁²·n²/(εM^(3/2)R), which is at most ε times the size of r. The same for g-walls. (For i = 0 use W_J, V_J ≤ 3n.) So at each of the ten steps all but a share 12ε of the members z have W(z) **and** V(z) crossed inside J before r. As 120ε < 1, some member z has this at all ten steps. The ten stretches "in J before r" are disjoint. So the word of W(z), V(z) has at least 11 runs, against Lemma 5.3.

So no whole number M with these two properties exists. The smallest M allowed by the first has order c^(−6), so c^(−60) ≥ C⁻¹·cn, that is c ≤ C·n^(−1/61). ∎

**Theorem 54.24 (no uphill condition; TWO READERS: B502, B503).** *Let all a₂ = 0, ratios t_x > 0 arbitrary, and let e be any direction. Put a_p = e·grad p, b_q = e·grad q, d_x = e·grad w_x. For every ε > 0 there is K, which depends on ε only, such that for n ≥ K and for all but ε·n² members of a family the line a = d_x − t_x·b in the (b, a)-plane meets the closed box of K × K ranks that contains (b_q, a_p).* No uphill direction is assumed.

**Proof.** Members with dependent vectors have a_p + t_x·b_q = d_x, so they have the property. The others are moved slightly as in 54.22. Let n and K be powers of 2, boxes as in 54.22. A falling line meets at most 2n/N boxes of size N. For an exceptional member take the largest N ≥ K for which the line of x misses the box; the box of size 2N is met, or N = n. In one box the hubs whose line misses it split into two sets, on which e or −e is uphill for all triples of the box. A hub meets at most n/N boxes of size 2N, so it is counted in at most 4n/N boxes of size N. Cut the hubs of each box and sign into batches of at most N. There are at most 4n²/N² full and 2n²/N² other batches. By Theorem 54.23 each batch has at most C·N^(2 − 1/61) members, in all at most 6C·n²·N^(−1/61). Add over N = K, 2K, 4K, …. ∎

### 10.4 Both at once: Theorem J
**Theorem 54.25 (Theorem J; LEAN, second statement in one chart; TWO READERS: B504, B505).** *Let a₂ and t_x both be arbitrary, with t_x − a₂ > 0 for all a and x. Suppose that one direction is uphill for all triples: e·grad(p + (t_x − a₂)·q − w_x) > 0 for all a, b, x. Then every family has at most C·n^(2 − 1/60) members.* If in addition the members of each b follow each other along Γ without a break, it has at most C·n^(7/4) members in a chart.

Nothing published is quoted in the proof.

**The curves B_ax.** For a pair (a, x) put E_ax = p + s_ax·g − w_x = min over q of L_aqx. It is concave and strictly grows uphill, so its zero set B_ax is a graph over the height. F_x = min over a of E_ax.

*Fact 1.* Let z be the point of the member (a, b, x). Then z lies on B_ax, strictly below B_ax′ for every other hub x′, and strictly above B_a′x for every other a′. For E_ax′(z) = F_x′(z) < 0, because the a that gives the minimum does not depend on the hub; and E_a′x(z) > F_x(z) = 0.

*Fact 2.* Two different curves B_ax, B_a′x′ cross at most twice. Write E_ax = s_ax(g − k_ax) with the affine function k_ax = (w_x − p)/s_ax. At a crossing g = k_ax = k_a′x′. So it lies on a line, and on this line the concave E_ax has at most two zeros.

**Lemma 10.3 (events).** *Let z₁, …, z_m, z_i = (a_i, b, x_i), be members of a family with the same b, in a stretch I of heights, and B_ik = B_(a_i x_k). Consider*
- *(1) i, i′, k different, z_i′ above B_ik and z_i above B_i′k; then B_ik and B_i′k cross over I;*
- *(2) i, k, k′ different, z_k′ below B_ik and z_k below B_ik′; then B_ik and B_ik′ cross over I;*
- *(3) l ≠ h, i ≠ k, l and h different from i and k, z_l above B_ik and z_h below B_ik; then B_ik and B_lh cross over I.*

*For m ≥ m₀ there are at least c·m³ events (1), or at least c·m³ events (2), or at least c·m⁴ events (3); m₀ and c are absolute.*

**Proof.** *Crossings, with Fact 1.* (1) At the height of z_i: B_i′k < z_i < B_ik. At z_i′: B_ik < z_i′ < B_i′k. (2) At z_k: B_ik < z_k < B_ik′. At z_k′: B_ik′ < z_k′ < B_ik. (3) At z_l: B_ik < z_l < B_lh. At z_h: B_lh < z_h < B_ik. Each time the order changes between two heights of I. *Count.* Let α_ik be the share of the z_l that lie below B_ik. One of three kinds holds for at least a third of the pairs i ≠ k. *Middle, 1/16 ≤ α ≤ 15/16:* each such pair gives at least (15/256)m² − O(m) events (3). *Low, α < 1/16:* let L_k be the set of the i with (i, k) low, Σ|L_k| = u·m² with u ≥ 1/3 − o(1). Of the ordered pairs i, i′ in L_k all but (1/8)m|L_k| + O(m) are events (1). By Cauchy's inequality the sum over k is at least u(u − 1/8)m³ − O(m²) ≥ m³/15 for large m. *High:* the same with fixed i, giving events (2). ∎

**Lemma 10.4 (count).** *Cut Γ into stretches. A slot is a pair (b, stretch) that contains members of the family. If there are at most 2n slots and at most B of them in each stretch, the family has at most C(B^(1/4)·n^(7/4) + B^(1/3)·n^(5/3) + n) members in the chart.*

**Proof.** An event (3) names four vectors a_i, x_k, a_l, x_h, one of n⁴ choices. Its two curves cross at most twice, so the event happens in at most 2 stretches, hence in at most 2B slots, and in a slot the names fix it (b and a_i fix z_i). So Σm⁴ ≤ C·n⁴·B over the slots of that kind (m = number of members of the slot). Events (1) and (2) name three vectors, so Σm³ ≤ C·n³·B over the slots of these kinds. Use Hölder's inequality over 2n slots. Slots with m < m₀ add at most 2m₀n. ∎ With B = 1 this is the last sentence of the theorem.

**Lemma 10.5 (three levels).** *Let z₁, z₂ be members with the same a, c₁, c₂ points of one cell C_q at their heights, z_i strictly uphill of c_i. Then no point u of Γ at a height between them lies on or downhill of the segment c₁c₂.*

**Proof.** Let y be the hub of u and q_i = g at z_i. L_(a,q_i,y)(z_i) = F_y(z_i) ≤ 0, so L_(a,q_i,y)(c_i) < 0 by (DIR), and q ≤ q_i at c_i gives L_aqy(c_i) < 0. So L_aqy < 0 on the segment and, by (DIR), at u. But L_aqy(u) ≥ F_y(u) = 0. ∎

**Lemma 10.6 (return rule).** *Say that q′ is higher than q if e·grad q′ < e·grad q. Let z₁, z₃ be members with the same hub x, at heights z₁ < z₃, with functions β, γ from Q. Suppose that γ is higher than β and C_γ holds a member at a height below z₁, or that β is higher than γ and C_β holds a member at a height above z₃. Then no member at a height between z₁ and z₃ has a function that is higher than both β and γ.*

**Proof.** (0) *If u is in C_q and z is at the same height, in the cell of q′ only, and q′ is higher than q, then z is strictly uphill of u*: the affine function q − q′ is > 0 at z, ≤ 0 at u, and grows uphill. In the same way z is strictly downhill of u if q is higher than q′. Take the first case; the second is its mirror image. C_γ is convex, so it contains the segment from the lower member to z₃; let u, u′ be its points at the heights of z₁ and of z. By (0) z₁ is strictly downhill of u. The segments z₁z₃ and uz₃ meet at z₃, so the point y of z₁z₃ at the height of z is strictly downhill of u′. If the function of z were higher than γ, z would be uphill of u′ by (0), so of y. F_x is concave and 0 at z₁ and z₃, so F_x(y) ≥ 0 and F_x(z) > 0 by (DIR), which is false on Γ. ∎

**Proof of 54.25.** Take one chart and a family E with ε·n² members. Cut Γ into K stretches with equally many members, where β = cε⁴ and K = 16/β rounded up. Call b **interior** in a stretch if it has members of E in an earlier and in a later stretch. Every b is present and not interior in at most 2 stretches.

*Case 1: at least half of E lies in slots with b not interior.* These are at most 2n slots. At most 2/β stretches have more than βn of them; these stretches hold at most |E|/8 members. The other stretches hold at most C(β^(1/4) + β^(1/3))·n² + C·n members by Lemma 10.4 with B = βn. For c small and n ≥ C/ε this is less than |E|/8. Contradiction.

*Case 2.* Then one stretch J holds a set S of at least |E|/(2K) members whose b is interior in J. So for every such b the cell C_q reaches over all heights of J. "Rank" means the order of the b's by "higher".

(i) By Lemma 10.6, if two members of S have a common hub, no member of S at a height between them, whatever its hub, is higher than both. (The b's of S are interior in J, so the members outside J that the lemma asks for exist.) So along each hub the ranks first fall and then rise. Keep the larger part T, |T| ≥ |S|/2, say the rising one (else turn the heights round). Write |T| = ε₂·n².

(ii) *Most hubs are interior.* Cut T into R stretches with equally many members. Let H_k be the set of hubs present and not interior in stretch k (with respect to T), h_k = |H_k|, Σh_k ≤ 2n, and t_k the number of members of T in stretch k with hub in H_k. If t_k > 6n, divide these members by rank into a lower, a middle and an upper third, without dividing a b (error at most 2n for each third). Let P_k be the set of the a's of the upper third and Q_k the set of the b's of the middle third; both are empty if t_k ≤ 6n. A pair (a, b) lies in P_k × Q_k for at most 2 values of k: otherwise take upper members z₁, z₂ with this a in the first and the last of three such stretches, and a lower member u in the one between; by (0) z₁, z₂ are uphill of C_q and u is downhill of it, against Lemma 10.5. So Σ|P_k||Q_k| ≤ 2n². The upper third has at most h_k|P_k| and the middle third at most h_k|Q_k| members, so t_k ≤ 3h_k(|P_k||Q_k|)^(1/2) + 6n. Let λ = cε₂². At most 2/λ stretches have h_k > λn; they hold at most 2|T|/(λR) members. For the others Cauchy's inequality gives Σt_k ≤ 3(2λn²·2n²)^(1/2) + 6nR. With R = C/λ and n ≥ C·R/ε₂ all this is less than |T|/2.

(iii) So some stretch holds a set T′ of at least |T|/(2R) members whose hubs have members of T before and after the stretch. Let z < z′ be in T′, y the hub of z′ and z″ a member of y in T before the stretch. By (i) rank z ≤ max(rank z″, rank z′) = rank z′. So the rank never falls along T′, and the members of each b follow each other without a break. By Lemma 10.4 with B = 1, |T′| ≤ C·n^(7/4).

*Sizes.* K has order ε^(−4), ε₂ order ε⁵, R order ε^(−10), so |T′| ≥ c·ε^15·n², hence ε ≤ C·n^(−1/60). The side condition n ≥ C·R/ε₂ fails only if ε ≤ C·n^(−1/15), which is smaller. ∎

### 10.5 No uphill direction: slopes that are spread out in the plane
Here no uphill direction is assumed anywhere. By Theorem 54.22 almost every member lies near its own line, for every direction. We show that this is impossible for order n² members if the slopes of one group are spread out in the plane. "Slope" is short for the gradient, a point of the plane: P_a = grad p, Q_b = grad q, D_x = grad w_x. Let φ_a(z) = P_a + s_a·z.

**Words.** Let w be a function with w(t) → 0 as t → 0. A finite set Q of points of the plane, |Q| ≤ n, is **w-tame** if after one invertible affine map it lies in the unit disc and for all t > 0 the sum of 1/|q − q′| over the ordered pairs of points of Q with 0 < |q − q′| ≤ t is at most w(t)·n². (Examples: a square lattice of n points, evenly spread random points. Not tame: n even points on a curve, or tight clusters.) A **system** is a set of triples (a, b, x), no two of which share two entries, with at most n values of each entry. For each direction e we put the labels b in an order by the numbers e·Q_b, and the labels x in an order by the numbers e·D_x; ties are broken in some way, the same for all triples. A triple is **M₀-near for the direction e** if the line d = e·P_a + s_a·t in the (t, d)-plane has a point (t, d) with the following property. If t > e·Q_b, at most M₀ of the labels b′ after b have e·Q_b′ < t; if t < e·Q_b, at most M₀ of the labels b′ before b have e·Q_b′ > t; and the same for d and the labels x. (Labels with equal numbers count here. If one counted only the numbers strictly between, Theorems 54.26 and 54.28 would be false: with all D_x equal every triple would be near.) A complete M × M grid is a set of triples (a_i, b_j, x_(i+j)), 0 ≤ i, j < M, with M different a's and M different b's.

**Theorem 54.26 (S1; no uphill condition; TWO READERS: B506, B507; rests on two published theorems, of Tao and of Furstenberg and Katznelson).** *For all c > 0, M₀, M and w there is n₀. Let n ≥ n₀, 1/2 ≤ s_a ≤ 2, and let a system have at least c·n² triples, all with Q_b in one w-tame set, where different b have different Q_b. Suppose that for each of six fixed directions, pairwise at an angle of at least 30° after the affine map, at least half of the triples are M₀-near. Then the system contains a complete M × M grid. The same holds if the D_x in place of the Q_b lie in a w-tame set and are different for different x.*

**Theorem 54.27 (S0, exact case; no uphill condition; TWO READERS: B506, B507; rests on the theorems of Szemerédi and Trotter, of Tao, of Sanders, and of Furstenberg and Katznelson).** *For all c > 0 and M there is n₀: if n ≥ n₀, all s_a ≠ 0, the Q_b are different, the D_x are different, and a system has at least c·n² triples with D_x = φ_a(Q_b) exactly, then it contains a complete M × M grid.* Here the Q_b may lie anywhere, also on a line.

**Theorem 54.28 (S2, points on a curve; no uphill condition; TWO READERS: B506, B507; nothing published is quoted).** *Let G be a simple closed C² curve with positive curvature (so G is strictly convex) and c, K, M₀ > 0. For n ≥ n₀ there is no system with c·n² triples, 1/2 ≤ s_a ≤ 2, all Q_b on G at mutual distances ≥ 1/(Kn), for which at least half of the triples are M₀-near in each of six directions pairwise at an angle of at least 30°.*

**Corollary 54.29 (families; no uphill condition; TWO READERS: B506, B507; rests on 54.26 and on the grid theorem of Addendum 53).** *Let all t_x = 1 and |a₂| ≤ 1/2. For every c > 0 and w there is n₀ such that for n ≥ n₀ no family has c·n² members whose slopes grad q_b lie in one w-tame set, and none has c·n² members whose slopes grad w_x lie in one w-tame set.*

**Proof of the corollary.** Two b's with the same gradient differ by a constant, and only the lower one is ever the minimum g. So the b's that occur in members have different slopes; the same for the hubs, since all t_x are equal. If the three vectors of a member are dependent, then x = a + s_a·b. A linear function that shows a member of this hub x is 0 on x, so also on a and on b; so x has only this one member. We leave these members out, at most n. At least a third of the c·n² members are left with their point in one chart, for large n. Take six directions that are 30° apart after the affine map of the tame set. By Theorem 54.22 all but C·n²/M₀^(1/2) members are M₀-near for each of them (with the order of the labels that the small move there gives: a point of the closed box of M₀ × M₀ ranks has fewer than M₀ labels between it and b, or x); choose a power of two M₀ so that this is at most c·n²/6. Here s_a = 1 − a₂ lies in [1/2, 3/2]. By Theorem 54.26 the family contains complete M × M grids for every M once n is large. The last part of section 7.3 excludes this for some M: its proof takes any strict faces of vectors of R⁵ in this pattern. ∎

#### Proof of Theorem 54.26
C and c, c′, … stand for positive constants that may change from line to line and do not depend on n. The order of choice is: c, M₀, w, M; then K; then L; then T; then n. The constants c, c′, c₁, …, c₅ and C do not depend on L or T, except where c(L) is written. We apply the affine map of the tame set to all Q_b and its linear part to all D_x and P_a (with a shift); this keeps the s_a and the ranks in the corresponding directions.

*Step 0. From ranks to distances.* Each triple is near for some of the six directions, on average for at least 3. If a share σ is near for two or more, 3 ≤ (1 − σ) + 6σ, so σ ≥ 2/5. So for one pair e, e′ of directions at least (2/75)c·n² triples are near for both. All Q_b that occur lie in the unit disc. For all but C·M₀·n/K of these b the M₀ + 1 next labels in the order, on each side of b, have numbers at distance at most K/n from e·Q_b, unless there are fewer than M₀ + 1 labels left on that side (at most C·M₀ exceptions). For the other b we have |t − e·Q_b| ≤ K/n. Each b lies in at most n triples. For fixed a the numbers e·P_a + s_a·t with |t| ≤ 2 fill an interval of length at most 8, and in the same way all but C·M₀·n/K + C·M₀ of the x that a meets have near neighbours. (Further points only make gaps smaller. This is why a share of Q in a tame set is enough.) So for K large at least c₁n² triples satisfy |e·(D_x − φ_a(Q_b))| ≤ 3K/n, the same for e′, and therefore

(10.2) |D_x − φ_a(Q_b)| ≤ C·K/n.

*Step 1. Isolation.* Let T be a large constant. A pair of points of the tame set at distance ≤ T/n adds at least n/T to the sum. So there are at most T·w(T/n)·n = o(n) such pairs. Drop the triples with such a b: o(n²). Now the Q_b in use have mutual distances > T/n. Keep only hubs with at least c′n triples; then choose an a₀ that meets at least c′n of these hubs and keep only the hubs that it meets. At least c′²n² triples are left. Shift so that P_(a₀) = 0. By (10.2) the D_x in use lie within CK/n of the different points φ_(a₀)(Q_b), so their mutual distances are at least T/(2n) − 2CK/n ≥ T/(4n) for T ≥ 8CK. All D_x and P_a in use are now bounded. Keep only the a with at least c″n triples. We call this isolation:

(10.3) *two points Q_b in use, or two points D_x in use, at distance ≤ T/(4n) belong to the same label.*

Consequence: at most 1/c″ of the maps φ_a lie in one ball of radius CK/n. For two such maps send Q_b to the same hub by (10.3), and (b, x) determines a; so their sets of b are disjoint.

*Step 2. Few pairs span a rich strip.* **Lemma 10.7.** *For w-tame Q in the unit disc and every C₁ the number of pairs q ≠ q′ of Q for which the strip of half-width C₁/n around the line qq′ contains at least r points of Q is at most η(r)·n², where η(r) → 0 as r → ∞; η depends on w and C₁ only.*

**Proof.** We may take w bounded and constant for t ≥ 2. Let 0 < ρ < 1, W = C₂rρ/n with C₂ = e^(−π)/2; for r > n there is nothing to prove, so W < ρ. For u > 0 let G_u(z) = u^(−2)·exp(−π|z|²/u²). Its integral along a line at distance δ from 0 is u^(−1)·exp(−πδ²/u²). Let μ be the sum of the point masses on Q, h = μ∗G_W − μ∗G_ρ, and Xh(l) the integral of h along the line l. Let N(l) be the number of points of Q within W of l. If N(l) ≥ r, the first part gives at least e^(−π)N(l)/W ≥ 2n/ρ and the second at most n/ρ, so Xh(l) ≥ e^(−π)N(l)/(2W). By Plancherel's formula for line integrals ‖Xh‖² = C∫|ĥ(ξ)|²/|ξ| dξ, and ĥ = μ̂·(exp(−πW²k²) − exp(−πρ²k²)), k = |ξ|. The square of the bracket divided by k is at most C·Σ_j ρ_j·exp(−πρ_j²k²), summed over ρ_j = 2^(−j)ρ ≥ W/2 (look at k < 1/ρ, at 1/ρ ≤ k ≤ 1/W and at k > 1/W separately). And ∫|μ̂|²·exp(−πρ_j²k²) dξ = ρ_j^(−2)·Σ_(q,q′) exp(−π|q − q′|²/ρ_j²). So

‖Xh‖² ≤ C·Σ_j ρ_j^(−1)·Σ_(q,q′) exp(−π|q − q′|²/ρ_j²) ≤ C·n/W + C·Σ_(q≠q′) min(1, (ρ/|q − q′|)²)/|q − q′| ≤ C·n/W + C·n²·w₁(ρ),

where w₁(ρ) = Σ_(i≥0) 4^(−i)·w(2^i·ρ) → 0 as ρ → 0. So the integral of N(l)² over the lines with N(l) ≥ r is at most CW²(n²w₁(ρ) + n/W). For a pair as in the lemma with C₁/n ≤ W/10 (true for r ≥ C/ρ) there is a set of lines of measure at least cW² that have the whole strip, as far as it lies in the disc, within W. So the number of pairs is at most C(n²w₁(ρ) + n/W) = C·n²(w₁(ρ) + 1/(C₂rρ)). Choose ρ small, then r large. ∎

*Step 3. At most C·n rich maps.* Let Ψ be a set of maps ψ(z) = P + sz, 1/4 ≤ s ≤ 4, with mutual distances ≥ 1/n (in the parameters s, P), such that each ψ has at least c₂n pairs (b, b′) with |ψ(Q_b) − Q_b′| ≤ CK/n. Then |Ψ| ≤ C·n. *Proof.* By (10.3) b determines b′ and the other way round. Consider pairs of such pairs, (b₁, b₁′), (b₂, b₂′): at least c·n² for each ψ. Leave out those with |Q_b₁ − Q_b₂| ≤ η, at most η·w(η)·n², and those for which (b₁′, b₂′) spans a strip of half-width C₁/n with at least r points. With η small, then C₁ = CK/η, then r large (Lemma 10.7), at least half remain. Count the remaining quadruples (b₁, b₂, b₁′, b₂′) over all ψ. Given b₁, b₂, b₁′, the point ψ(Q_b₂) lies on the line through ψ(Q_b₁) in the direction Q_b₂ − Q_b₁, so all possible points Q_b₂′ lie in one strip of half-width C₁/n around the line through Q_b₁′ and any one of them. So there are at most r of them, and at most r·n³ quadruples. A quadruple belongs to at most C(η) maps of Ψ, because two points at distance ≥ η fix ψ up to C/n. So |Ψ|·c·n² ≤ C·r·n³. ∎

*Step 4. A set that is nearly a group.* Let 𝓗 be the group of the maps z → P + sz, s > 0. By Cauchy's inequality there are at least c·n³ pairs of triples (a, b, x), (a′, b′, x) with a common hub, so for at least c·n² pairs (a, a′) there are at least cn common hubs. Then φ_a′^(−1)φ_a sends at least cn points Q_b within CK/n of points Q_b′. By Step 3 these products lie in C·n balls of radius 1/n.

We now use Tao's theorem in the form for covering numbers (section 13, item T). It needs a group with a two-sided invariant measure. 𝓗 has none, but SL₃(R) has one, and

z → P + sz corresponds to s^(−2/3)·[[s·1₂, P], [0, 1]] in SL₃(R)

is an isomorphism onto a closed subgroup; on bounded parts distances change by bounded factors only. Take the sets {φ_a^(−1)} and {φ_a}; each has covering number between cn and n at the scale 1/n. At least c·n² of the products φ_a′^(−1)φ_a lie in C·n balls of radius 1/n, so by Cauchy's inequality at least c·n³ pairs of products agree up to C/n: the energy at this scale is as large as it can be, up to a constant. This is the hypothesis. The theorem gives a set H₀ in a fixed bounded part of SL₃(R), covered by C·n balls of radius 1/n, with H₀ = H₀^(−1) and H₀·H₀ contained in at most C translates of H₀, and an element y in a fixed bounded part, such that H₀y contains φ_a for a set A′ of at least cn of the a's. (H₀ need not lie in the subgroup.) Before this step we left out all a with few triples, so the a in A′ have at least c·n² triples.

Let H be the set of all products v·φ_a′^(−1)φ_a·v′ with a, a′ in A′ and v, v′ in the ball of radius 1/n around 1 in 𝓗 (a ball chosen with v^(−1) in it for every v in it). H is open, H = H^(−1), 1 lies in H. Since φ_a′^(−1)φ_a lies in y^(−1)H₀²y, every power H^m lies within C_m/n of y^(−1)H₀^(2m)y, so H^m is covered by C_m·n balls of radius 1/n. In a left invariant measure on 𝓗 (dimension 3) this means |H^m| ≤ C_m·n^(−2). And |H| ≥ c·n^(−2), because the elements φ_(a₁)^(−1)φ_a, a in A′, fill at least cn different balls. Fix a₁ in A′. Then φ_a lies in φ_(a₁)H for all a in A′.

*Orbits.* Keep only the b with at least cn triples with a in A′, called B′; at least c·n² triples remain. Choose b₁, …, b_k in B′, as many as possible, whose sets of hubs (from triples with a in A′) are disjoint; k ≤ 1/c. Every b in B′ shares a hub with some b_i: φ_a(Q_b) and φ_a′(Q_(b_i)) are both within CK/n of D_x. So Q_b lies within C/n of the set H·Q_(b_i). (From here on K is fixed and belongs to C.) Let Y be the C/n-neighbourhood of the union of the sets H⁶Q_(b_i) and Z = φ_(a₁)H⁶. Then |Y| ≤ C·n^(−1) (area) and |Z| ≤ C·n^(−2).

*Step 5. One small step with all its powers.* **Lemma 10.8.** *Let H be a bounded open set in 𝓗 with 1 in H = H^(−1) and |H²| ≤ K₀|H|, |·| a left invariant measure, L ≥ 1. There is a set S = S^(−1) containing 1 with |S| ≥ c(K₀, L)·|H| and S^L contained in H⁴.* (The constant depends also on the bounded part of 𝓗 in which H lies.)

**Proof.** (After Sanders and Croot, Sisask; this version was written by reader B506.) For 0 < t ≤ 1 let f(t) be the infimum of |VH|/|H| over open V ⊂ H with |V| ≥ t|H|. It lies between 1 and K₀ and does not fall when t grows. Let c₀ > 0 be such that |V^(−1)| ≥ c₀|V| for V ⊂ H, and c₃ = c₀/(2K₀). As f is bounded, among t = 1, c₃, c₃·c₃², …, each number c₃ times the square of the one before, a bounded number of steps leads to a t ≥ t₀(K₀, L) with f(c₃t²) ≥ (1 − 1/(8L))·f(t). Take V with |V| ≥ t|H| and |VH| ≤ (1 + 1/(8L))·f(t)·|H|, and S = {g : |V ∩ gV| ≥ c₃t²|H|}. Then 1 lies in S and S = S^(−1). For g in S the set V ∩ gV is one of the sets allowed in f(c₃t²), and (V ∩ gV)H lies in VH ∩ gVH. So |VH ∩ gVH| ≥ (1 − 1/(4L))|VH|, that is, g moves at most a share 1/(4L) of VH out of VH. For g = g₁⋯g_L with g_i in S at most a share 1/4 is moved out. So gVH meets VH, and g lies in VHH^(−1)V^(−1) ⊂ H⁴. *Size:* ∫|V ∩ gV| dg = |V|·|V^(−1)| ≥ c₀t²|H|². The integrand is 0 outside H², it is at most |H|, and outside S it is below c₃t²|H|. So |S||H| + c₃t²|H|·K₀|H| ≥ c₀t²|H|², which gives |S| ≥ (c₀/2)t²|H|. ∎

A ball of radius T/n around 1 has measure at most C·T³·n^(−3), and |S| ≥ c(L)·n^(−2). So for n large there is u in S at distance > T/n from 1, and all powers u^i with |i| ≤ L lie in H⁴. Two of them are at least c·T/n apart: for u = (s, P) the power u^k has ratio s^k and shift P(1 + s + … + s^(k−1)), and for k ≥ 1 we have |s^k − 1| ≥ min(1, s^(k−1))·|s − 1| and |P|(1 + … + s^(k−1)) ≥ |P|. Here s^(k−1) is bounded below, because all these powers lie in the bounded set H⁴.

*Step 6. The grid.* For a triple (a, b, x) with a in A′, b in B′ and 1 ≤ i, j ≤ L the map φ_a·u^(−i) lies in φ_(a₁)H·H⁴ ⊂ Z, and u^(−j)Q_b lies in Y. For each triple and (i, j) the points (z, y) of Z × Y (slightly enlarged) within 1/n of (φ_a·u^(−i), u^(−j)Q_b) have measure at least c·n^(−5). In all this is c·n²·L²·n^(−5), against |Z||Y| ≤ C·n^(−3). So for some (z, y) there are at least c₄L² choices of (i, j) and triple, with multiplicity, for which

φ_a is within C/n of z·u^i, Q_b is within C/n of u^j·y.

c₄ does not depend on L. For given j there is only one such b, by (10.3) with T large; call it b_j. For given i there are at most C such a's (Step 1). So at least cL² pairs (i, j) occur. Choose for each i one of its a's, at random, and call it a_i; some choice keeps at least c₅L² pairs (i, j) for which there is a triple (a_i, b_j, x). For this triple D_x is within C/n of φ_(a_i)(Q_(b_j)), which is within C/n of z·u^(i+j)·y. By (10.3) x depends on i + j only.

By the theorem of Furstenberg and Katznelson (section 13, item FK), for L large there are i₀, j₀ and d ≥ 1 such that all pairs (i₀ + di, j₀ + dj), 0 ≤ i, j < 3M, occur. Put a(i) = a_(i₀+di), b(j) = b_(j₀+dj), and let h(i + j) be the hub. The a(i) are different, because the z·u^i are at least c·T/n apart. The b(j) are different: if b(j) = b(j′) with j < j′, the triples (a(j′ − j), b(j), h(j′)) and (a(0), b(j′), h(j′)) share b and the hub, but have different a's, which is not allowed. So the triples (a(i), b(j), h(i + j)), 0 ≤ i, j < M, are a complete M × M grid. (Its hubs h(m), 0 ≤ m ≤ 2M − 2, are different too: use b(0) with a(m) and a(m′).)

*Tame D_x.* Exchange the roles: Q_b = φ_a^(−1)(D_x), ratios 1/s_a in [1/2, 2]. A triple is M₀-near in the old sense exactly if it is in the new one, as the line is the same. The result is a grid (a(i), x(j), b(i + j)), 0 ≤ i, j < 3M. The triples with a(M − 1 − i), b(M + k), x(i + k + 1), 0 ≤ i, k < M, belong to it, because (M − 1 − i) + (i + k + 1) = M + k. This is a complete M × M grid in the old sense. ∎

#### Proof of Theorem 54.27
Keep the a's with the more frequent sign of s_a. Quotients φ_a′^(−1)φ_a then have positive ratio. As in Step 4 at least c·n² of these quotients send at least cn of the points Q_b to points Q_b′, now exactly. Take a direction e for which the numbers e·Q_b are different and different quotients ψ = (s, P) give different pairs (s, e·P). Each rich quotient gives a line that contains at least cn of the at most n² points (e·Q_b, e·Q_b′). By Theorem 2 of Szemerédi and Trotter, used for n² points and lines with at least cn ≤ n points, there are at most C·n⁴/(cn)³ = C·n such lines. Maps φ_a that are equal have disjoint sets of b, so at most 1/c a's give the same map, once a's with few triples are left out. Tao's theorem in the group of maps with the counting measure gives a finite set H₀ and A′ as in Step 4, now with exact products; the orbits are the same with "equal" for "within C/n". In place of Lemma 10.8 use the theorem of Sanders for the finite set H: S^L ⊂ H⁴ with |S| ≥ c(L)|H|, so for n large S contains u ≠ 1. No power of u is 1, because its ratio is positive. Step 6 goes through with exact equalities; the D_x are different for different x. ∎

#### Proof of Theorem 54.28
**Lemma 10.9.** *Let ψ ≠ 1 be a map z → P + sz, s > 0, and G a closed strictly convex curve. There are no three points z of G with ψ(z) on G.*

**Proof.** Let U be the convex region of G; every inner point of a segment between two points of U that are different lies in the inside of U, and a line meets G at most twice. *s = 1,* shift v ≠ 0. Order the three points across the direction v. If two of them, z and z′, lie on one line parallel to v, this line contains the points z, z′, z + v, z′ + v of G, which are at least three. Otherwise let z be the middle one. The line through z parallel to v meets G in z and z + v. It meets the segment of the two other points in an inner point z + κv of U, so 0 < κ < 1; and the segment of their images in z + (κ + 1)v, so κ + 1 < 1. Contradiction. *s ≠ 1:* replace ψ by its inverse if s < 1 (and the points by their images), so s > 1; let the fixed point be 0. If 0 lies in the closed triangle of the three points, then 0 lies in U, and for one of the points z ≠ 0 the point z is an inner point of the segment from 0 to sz, so it lies inside U and not on G. If 0 is outside, the triangle is seen from 0 under an angle below 180°. If two points lie on one ray, z and κz with κ > 1, the ray contains z, κz, sz, sκz, at least three different points of G. Otherwise let z be the middle one. The line through 0 and z meets G in z and sz only. It meets the segment of the two others in a point κz inside U, so 1 < κ < s, and the segment of their images in sκz, so sκ < s. Contradiction. ∎

*Proof of the theorem.* Step 0 needs only that the Q_b are bounded. (Its constant K is not the K of this theorem; below, K is the one of the theorem.) It gives c₁n² triples with (10.2). Leave out a's and hubs with few triples. As in Step 4 there are at least c′n² pairs (a, a′) for which ψ = φ_a′^(−1)φ_a sends at least c′n of the Q_b within C/n of points of G. Because of the distances ≥ 1/(Kn) on G, three of these points have mutual distances ≥ c₆.

(i) *ψ tends to 1 as n → ∞, uniformly.* Otherwise there is a limit ψ₀ ≠ 1 of such maps (ratios and shifts are bounded) that sends three different points of G to G, against Lemma 10.9.
(ii) *|ψ − 1| ≤ C/n.* Write ψ(z) − z = v + σz. As ψ(z) is within C/n of the C² curve G, the component of v + σz normal to G at z is at most C/n + C|ψ − 1|². The three linear forms (v, σ) → ⟨v + σz, normal at z⟩ at the three points have no common zero except 0: a zero with σ = 0 means that the tangents at three points of G are parallel to v, one with σ ≠ 0 that the tangents at three points pass through the point −v/σ, and both are true for at most two points of G. By compactness |ψ − 1| ≤ C(1/n + |ψ − 1|²), and with (i) the claim follows.
(iii) So for some a there are at least c′n maps φ_a′ within C/n of φ_a, and these a′ have at least c·n² triples (a′, b, x). For all of them |D_x − φ_a(Q_b)| ≤ C/n, and (b, x) determines a′. So there are at least c·n² pairs (b, x) with |D_x − φ_a(Q_b)| ≤ C/n. But the points φ_a(Q_b) have mutual distances ≥ 1/(2Kn), so for each x there are at most C such b, in all at most C·n. Contradiction for n large. ∎

### 10.6 What is still open for (2C)
(2C) is the statement about two small groups in Addendum 50. In the form in which our working pages use it, the vectors are a = (1, a₂, p), b = (b₁, 1, q) and hubs (c₁, c₂, w), with a₂ and b₁ small, the bound for them fixed before n grows, and with free ratios c₂/c₁. (That the statement of Addendum 50 is equivalent to this form for one fixed small bound has been read by one reader, B152; the proof is not written out here.) **(2C) is open.** The table is for c₁, c₂ > 0 and for three groups without a further condition on their position. Cases with one flat group are settled in part without an uphill direction and are not repeated in it: Theorem 54.4 (one side bent, few ratios, the q_b in one plane), 54.5, 54.6 and 54.12. **If one group lies exactly in a 2-plane, order n² is excluded whatever the other two groups do, also with both sides bent (Theorem 54.30 in 10.7).** So every OPEN in the table is about the case with no exactly flat group.

| position | with one uphill direction for all triples | without |
|---|---|---|
| straight walls, one ratio (model problem) | C·n^(3/2) (54.8) | **o(n²)** (54.14) |
| straight walls, boundedly many ratios | C·n^(3/2) (54.20) | **o(n²)** (54.20) |
| straight walls, free ratios | C·n^(2 − 1/60) (54.25 with a₂ = 0; an earlier separate proof gives 2 − 1/61, 54.23) | OPEN; members lie near their lines (54.24); excluded if the slopes of the a's or of the b's are spread out in the plane (54.36) |
| one side bent, one ratio | C·n^(3/2) (54.21) | OPEN; excluded if the slopes of the b's or of the hubs are spread out in the plane and the bends are at most 1/2 (\|a₂\| ≤ 1/2) (54.29), and if the slopes of the b's lie on o(n/log²n) lines (54.33) or spread along fixed curved arcs, with no fixed share crowding at one point (54.34) |
| one side bent, free ratios | C·n^(2 − 1/60) (54.25) | OPEN, nothing proved |
| **both sides bent** | **OPEN**; settled if the curve meets the members of each b, or of each a, one after the other: C·n^(7/4) (54.31); if b₁ or a₂ takes o(n^(1/60)) values (54.31); if b₁ takes K values and the ratio c₂/c₁ takes K′ values with K·K′ = o(n), with an uphill direction for each value of b₁ (54.21 (b)); and for one ratio unless a₂ and b₁ both fall with the level (54.32) | OPEN, nothing proved |

What is missing, in order:
1. **Both sides bent, one uphill direction.** For one ratio one pattern is left: b₁ and a₂ both fall from each level to the next. (One small piece of it, a complete table in each of three slots, is excluded by Theorem 54.38.) For free ratios the families are left in which the members of each b and of each a are scattered along the curve. The proof of Theorem J breaks at two places. Two curves B_ax and B_a′x′ with four different vectors may then cross more than twice; Theorem 54.31 repairs this with other curves. And the return rule, Lemma 10.6, which reduces a general family to a sorted one, is no longer available. So 54.31 covers only families that are sorted by b or by a.
2. **No uphill direction, one side bent, one ratio.** Left are, among others, slopes in clusters whose insides are straight segments and whose centres do not lie on a curve, very uneven sets, and clusters inside clusters with a number of levels that grows with n; also slopes along smooth curves that are not analytic have not been settled in a text with two readers.
3. **No uphill direction, free ratios.** Left are slopes that are not spread out, for example on lines or curves.
4. **No uphill direction together with free ratios and a bent side, or with two bent sides:** nothing, except with one exactly flat group (54.30).
5. **Hubs with negative first entries.** If c₁, c₂ < 0 and at least two of the three groups are straight, the number of members is at most linear (54.37). With one straight group or none the question is open, unless two groups together have only o(n) directions of their first two coordinates (54.37 (c)). For ratios of negative sign and straight walls see the end of 10.2.

No family of order n² has been found in any open position; the largest known have order n^(3/2). That is no proof.

### 10.7 One group exactly in a 2-plane, the other two free
**Theorem 54.30 (no uphill condition; TWO READERS: B551, B552; nothing published is quoted).** *For every ε > 0 there is n₀: let S be a convex shape in 4-space with n ≥ n₀ corners and E a 2-plane. Triangular faces of S, no two with a common edge, each with at least one corner in E, number fewer than ε·n². The same holds for boundedly many 2-planes.*

So one group lies exactly in one 2-plane (or in boundedly many), and the other two groups are free: both sides may bend, the ratios are free, and no direction need be uphill. The proof uses only that no two members cross and no three overlap in a circle. It has five steps: seen from a point of the plane E, the corners in E become hubs on one line; the other corners get a cyclic order around that line; a counting argument finds in every dense family a 3 × 3 table of members in which every corner has further members in every gap of time; the lemmas on pairs and on circles of three from section 8 are proved again, now for such tables with free corners; and together they contradict each other. The full proof is in [ONE-FLAT-GROUP.md](ONE-FLAT-GROUP.md), in the wording of the page that B552 read, with small repairs; B551 read a draft of the same proof. Theorem 2 of that file contains Theorem 54.17, and Theorem 54.30 contains, without a rate, the case "B flat" of Theorem 54.9 (both comparisons checked by reader B561 only).

**Still open:** the case with no flat group, groups that are only nearly flat, a growing number of planes, and any useful rate (the proof gives only a power of log\*, the iterated logarithm). So (2C), the statement on edge-disjoint triangles and the constant 1/8 stay open. The two readers were Claude too; no human has checked the proof, and it is not in Lean. In (2C) any five vectors are independent, so a group there is never exactly flat: the theorem is the flat case without that condition and not a part of (2C) word for word. One dimension higher the statement is false (we have explicit convex shapes in 5-space with order V² such triangles, which are not part of this note); the first line of the proof that breaks there is "of three directions around the hub line, one lies between the other two".

### 10.8 Both sides bent; more cases without an uphill direction
These theorems were found last, in the night of December 26. Each had two fresh readers for its proof, except the last one, 54.38, a computer proof with one reader. The proofs are in [THREE-SLOTS.md](THREE-SLOTS.md) (54.38) and in the four files of the folder [round-three/](round-three/), with the readers' repairs; they are not repeated here. **None of them settles (2C).** "Slopes" are the gradients in the plane, as in 10.5. In the first two theorems a = (1, a₂, p), b = (b₁, 1, q), x = (c₁, c₂, w) with c₁, c₂ > 0, |a₂| < c₂/c₁ and |b₁| < c₁/c₂ for all pairs. Then (c₁, c₂) = A(1, a₂) + B(b₁, 1) with A, B > 0, and (DIR) means: one direction e with e·grad(A·p + B·q − w) > 0 for **all** triples (a, b, x). Under (DIR) the points of the members in each of the two charts lie on one curve Γ that is a graph over the height.

**Theorem 54.31 (BOTH SIDES BENT; NEEDS ONE UPHILL DIRECTION FOR ALL TRIPLES; TWO READERS: B511, B512).** *Let (DIR) hold; a₂, b₁ and the ratios are free. (a) If in each chart Γ meets the members of each b one after the other (between two members with the same b there is none with another b), a family has at most C·n^(7/4) members. The same for a in place of b. (b) If b₁ takes at most R values, or a₂ does, a family has at most C·R·n^(2 − 1/60) members.* The idea of (a): all curves are measured with one common slope β, at least as large as all b₁; then any two of them cross at most twice again. (b) follows from Theorem 54.25, class by class. ([P987](round-three/P987-both-sides-bent.md))

**Theorem 54.32 (BOTH SIDES BENT, ONE RATIO; NEEDS ONE UPHILL DIRECTION; TWO READERS: B514, B515, after a repair of the error term that both found).** *Let (DIR) hold and let c₂/c₁ be the same for all hubs. Order the b's, and the a's, by level (which one takes over when one goes uphill). If families with at least δ·n² members exist for arbitrarily large n, then, on average over the pieces of Γ (in either chart) that belong to one hub and carry many members, b₁ and a₂ both fall strictly from the lower to the higher level for all but a share o(1) of the pairs of labels in the piece.* So every other order of the bends gives o(n²) members, for example if b₁ never falls with the level. The case that is left is open. (P987, last part, with the exact meaning of "level")

**Theorem 54.33 (no uphill condition; TWO READERS: B516, B517; found by reader B513; rests on 54.21).** *Let all t_x = 1, b₁ = 0, |a₂| ≤ 1/2. If the slopes grad q_b lie on K lines, K ≤ n, a family has at most C·K^(1/2)·n^(3/2)·log n members, n ≥ 2.* This is o(n²) for K = o(n/log²n). ([P988](round-three/P988-slopes-on-lines-arcs-and-spread-out.md), part A)

**Theorem 54.34 (no uphill condition; TWO READERS: B518, B519, after a repair; rests on 54.22, nothing published is quoted).** *Let all t_x = 1, b₁ = 0, |a₂| ≤ 1/2, and c > 0. There is no sequence of families with n → ∞ and c·n² members each whose slopes grad q_b, after one affine map for each n, stay in the unit disc and have counting measures (divided by n) that converge to a measure without point masses which is carried by countably many analytic arcs without double points, none of them straight, or by one closed strictly convex curve.* Nothing is assumed about the distances between the slopes; tight clusters along such arcs are included. For arcs this contains what Theorem 54.28 gives for families. ([P990](round-three/P990-curved-arcs-and-clusters.md), Theorem K)

**Theorem 54.35 (clusters; no uphill condition; TWO READERS: B518, B519).** *Let a system in the sense of 10.5 have c·n² triples, near in rank in two directions at an angle of at least 30°, 1/2 ≤ s_a ≤ 2, and let its slopes Q_b lie in m clusters of diameter at most d with between g/C and C·g points each, n = m·g, the clusters at mutual distance at least d/C. Then, with c₂ > 0 and C′ that depend only on c, C and M₀, all triples being M₀-near, one pair of clusters already carries c₂·g² triples (a, b, b′), any two entries of which fix the third, with |ψ_a(Q_b) − Q_b′| ≤ C′·d/g for homotheties ψ_a with ratios in [1/4, 4].* So for families, as g → ∞: clusters with curved insides (as in 54.34, uniformly for all clusters, after one affine map for all) are excluded wherever their centres are. Clusters with spread-out insides are excluded too, but this rests on 54.26 with its published theorems and on the grid theorem. (P990, Theorem K2; the exact conditions are there)

**Theorem 54.36 (free ratios; no uphill condition; TWO READERS: B508, B510; the lemma on ratios: B510, B517; rests on 54.24, on 54.26 with the published theorems that it quotes, and on the grid theorem of Addendum 53).** *Let a₂ = b₁ = 0 and let the ratios t_x > 0 be arbitrary. For every c > 0 and w there is n₀ such that for n ≥ n₀ no family has c·n² members whose slopes grad q_b lie in one w-tame set, and none has c·n² members whose slopes grad p_a do.* For slopes of the hubs in a tame set nothing is claimed here. (P988, part D)

**Theorem 54.37 (hubs with both first entries negative; no uphill condition; TWO READERS: B509, B510 for (a); B510, B517 for (b) and (c)).** *Suppose that for all a, b, x the first two coordinates of a and of b are independent, and that a positive combination of the three pairs of first two coordinates is 0. Call a group straight if, after positive scaling, all its vectors have the same first two coordinates. (a) If two groups are straight, with k, m ≥ 2 vectors, a family has at most 2k + 2m − 4 members, so at most 4n − 4. (b) If all three are straight, with k, l, m ≥ 2 vectors: at most k + l + m − 3. (c) If two groups have K and K′ different directions of their first two coordinates and all groups have at most n vectors: at most 2(K + K′)·n.* ([P989](round-three/P989-negative-hubs.md))

**Theorem 54.38 (a small pattern that cannot occur; BOTH SIDES BENT, ONE RATIO; NEEDS ONE UPHILL DIRECTION; COMPUTER PROOF; ONE READER: B563).** *Let a₁, a₂, a₃ = (1, a₂, p), b₁, b₂, b₃ = (b₁, 1, q) and finitely many hubs x = (1, 1, w) be given, with a₂ < 1, b₁ < 1 and a₂·b₁ < 1 for all pairs, and let (DIR) hold for all triples. Cut the heights by two values into three slots. In one chart there are no nine members with nine different pairs (a, b) such that each slot contains three of them that show all three a's and all three b's.* The bends are free (falling, rising, mixed or none), and it does not matter which members share a hub. The proof is a contradiction between signs of determinants, found by a solver; the proof files were accepted by drat-trim, and the reader reached the same answer with a program of its own. This forbids one pattern and gives no bound for families. Two slots exist. Not covered: free ratios, no uphill direction, members from both charts. ([THREE-SLOTS.md](THREE-SLOTS.md))

Statements that nobody but their author has read were left out, here and in the files.

**In 5-space** each of these proofs has a first false line; it is named on its page.

## 11. All results in one table

| situation, n elements in each group | largest family | how checked |
|---|---|---|
| model problem, no condition | o(n²), no rate | THREE READERS, rests on Addendum 53 and published theorems |
| model problem, one direction uphill for all | at most 8n + 78·n^(3/2) | LEAN in one chart; THREE READERS |
| model problem, any one group flat | at most C·n^(3/2)·log n | THREE READERS |
| model problem, P or P′ flat | order n^(3/2), reached | TWO READERS; the order from below is in Nevo, Santos, Wilson |
| bent walls or a separating hyperplane, one group flat | at most 6·n^(3/2) + 19n | TWO READERS |
| K ratios t_x, one group flat | at most C·K^(1/2)·n^(3/2)·log n | TWO READERS |
| boundedly many ratios (up to a small share of the hubs) | o(n²), no rate | TWO READERS, rests on the first line |
| plane problem, signs (+) | at most 29·n^(3/2) | LEAN; THREE READERS |
| plane problem, all signs | at most C·n^(3/2)·log n; order n^(3/2) is reached | THREE READERS; from below TWO READERS |
| plane problem, only every three fit | o(n²), no rate | TWO READERS |
| one flat group, L levels, everything else arbitrary | at most 2m·L^(1/2) + m | THREE READERS |
| **one side bent, one ratio, ONE DIRECTION UPHILL for all** (54.21) | at most C·n^(3/2). Both sides bent, K values of b₁, K′ ratios, one direction uphill for each value of b₁: at most C·(KK′)^(1/2)·n^(3/2) | TWO READERS |
| **straight walls, free ratios, ONE DIRECTION UPHILL for all** (54.23) | at most C·n^(2 − 1/61) | TWO READERS |
| **one side bent, free ratios, ONE DIRECTION UPHILL for all** (54.25, Theorem J) | at most C·n^(2 − 1/60) | LEAN; TWO READERS |
| one side bent, one ratio, no uphill condition (54.22) | all but C·n²/M^(1/2) members lie within M ranks of their line, for each direction | TWO READERS |
| straight walls, free ratios, no uphill condition (54.24) | all but ε·n² members lie within K(ε) ranks of their line, for each direction | TWO READERS |
| one side bent (\|a₂\| ≤ 1/2), one ratio, no uphill condition, slopes of the b's or of the hubs spread out in the plane (54.29) | o(n²), no rate | TWO READERS, rests on Addendum 53 and published theorems |
| **one group exactly in a 2-plane, the other two groups free, no uphill condition** (54.30) | o(n²), no useful rate | TWO READERS |
| **both sides bent, ONE DIRECTION UPHILL for all, the members of each b (or of each a) follow each other** (54.31) | at most C·n^(7/4) | TWO READERS |
| both sides bent, ONE DIRECTION UPHILL for all, R values of b₁ or of a₂ (54.31) | at most C·R·n^(2 − 1/60) | TWO READERS |
| both sides bent, one ratio, ONE DIRECTION UPHILL for all (54.32) | order n² only if a₂ and b₁ both fall with the level | TWO READERS |
| clusters: one pair of clusters already carries a fixed share of its triples (54.35) | a reduction, no bound | TWO READERS |
| one side bent, one ratio, no uphill condition, slopes of the b's on K lines (54.33) | at most C·K^(1/2)·n^(3/2)·log n | TWO READERS |
| the same, slopes of the b's spread along fixed curved arcs, with no fixed share crowding at one point (54.34) | o(n²), no rate | TWO READERS |
| straight walls, free ratios, no uphill condition, slopes of the a's or of the b's spread out in the plane (54.36) | o(n²), no rate | TWO READERS, rests on Addendum 53 and published theorems |
| hubs with both first entries negative, two groups straight (54.37) | at most 4n − 4 | TWO READERS |
| both sides bent, one ratio, ONE DIRECTION UPHILL for all, three slots each showing all of three a's and three b's (54.38) | impossible; one small pattern, no bound | COMPUTER PROOF; ONE READER |
| systems of triples near their lines, no uphill condition (54.26 to 54.28) | order n² forces a complete M × M grid (54.26 for spread-out slopes, 54.27 for exact incidences); order n² is impossible for separated points on a convex curve (54.28) | TWO READERS; 54.26 and 54.27 rest on published theorems, 54.28 on none |

## 12. What Lean covers
**Theorem 54.10**, from the definitions on, with no assumption left. The statement in Lean, in words:
- P, Q, X are any three finite sets, also empty ones. Each i in P has an affine function p_i of the plane, each j in Q an affine function q_j, each hub x real numbers t_x > 0 and h_x.
- (i, j, x) is a member if there is a point v at which p_i is strictly smaller than all other p, q_j strictly smaller than all other q, p_i(v) + t_x·q_j(v) − h_x = 0, and p_i(v) + t_y·q_j(v) − h_y < 0 for every other hub y.
- A family is a finite set of members, no two with a common pair.
- Signs (+): there are linear coordinates in which all gradients of the p are (+, +) and all gradients of the q are (+, −).
- Conclusion: at most 2|X| + 27·√(|P||Q||X|) members, and at most 29·n^(3/2) if |P|, |Q|, |X| ≤ n.

General position is not assumed; the small move is part of the Lean proof. The Lean proof follows Lemmas 5.1 and 5.2 for hubs with constant w_x. The 10 runs of Lemma 5.3 are not a separate statement there; "a pair of walls serves at most 5 hubs" is. Axioms used: propext, Classical.choice, Quot.sound. A second run of the kernel over all files passed, and one reader who did not write them rebuilt the files and compared the statement with the paper text.

**Theorem 54.25 (Theorem J)**, with no assumption left. The first statement in Lean, in words:
- The three groups are any finite sets of vectors of ℝ⁵, at most n in each: (1, a₂, p), (0, 1, q) and hubs (1, t_x, w), with p, q, w in ℝ³. Repeated vectors and empty groups are allowed, and general position is not assumed.
- A member is a triple for which some linear function is 0 at its three vectors and positive at all others. A family is a set of members, no two of which share two vectors.
- **The uphill condition is a hypothesis:** t_x − a₂ > 0 for all pairs, and one direction e of ℝ³ with e·(p + (t_x − a₂)·q − w_x) > 0 for *all* triples, not only for members.
- Conclusion: at most C·n^(2 − 1/60) members. Lean proves it with C = 32000. This says something only for very large n: the bound is below n² from about n = 10^270 on.

The second statement (the members of each b follow each other) is checked in one chart, with 70·n^(7/4). That a whole family, seen in both charts, then has at most twice that number plus 2n members is easy by hand and is not in Lean. The proof follows 10.4 with small changes: two curves B_ax and B_a′x′ are shown to agree between any three heights at which they meet, and sizes are explicit. The same three standard axioms are used, and a second run of the kernel over all files passed. Reader B368, who did not write the files, compiled them again and compared the statement with the working page: the same, with remarks; the reader also gave an example with n = 3 and five members that meets all conditions.

**Theorem 54.8**, the bound 4|B| + 39(|P||P′||B|)^(1/2) in one chart under (DIR), with no assumption left. The step "for both charts at most twice as many" is not a statement of its own there.

**Theorem 54.14 (model problem), from two named assumptions.** Lean proves: *if* the two theorems below hold, *then* for every c > 0 there is n₀ such that for n ≥ n₀ and groups of at most n vectors (1, 0, p), (0, 1, q), (1, 1, w) in ℝ⁵ every family has at most c·n² members. There is no condition of general position and no uphill condition. The two theorems are not proved in Lean; they are hypotheses of the statement (file `MThree/Quoted.lean`):
- `FreimanZ`: Freiman's theorem in the whole numbers. For every K there are D and C such that every finite nonempty A ⊂ ℤ with |A + A| ≤ K|A| lies in a progression of dimension at most D and volume at most C|A|, which need not be proper.
- `FurstenbergKatznelson`: for every finite list of points v_j of ℤ^d and every δ > 0, if N is large, every part of [N]^d with at least δN^d points contains all a + t·v_j for some a and some whole number t > 0.

The other quoted theorems of section 7 are no assumptions there: the Balog-Szemerédi-Gowers step is proved, Plünnecke-Ruzsa comes from Mathlib, the bound of Davenport and Schinzel is replaced by a direct count, and the grid theorem is used from its Lean proof. Lean proves Theorem 54.15 in a weaker form without a rate, which is enough here. Reader B369, who did not write the files, compared both statements with the text and both assumptions with the published theorems, as far as a reading tool showed them (not on the raw pages): the assumptions are not stronger than what is published, and border cases do not make them false. A second run of the kernel over these files passed.

**The grid theorem** quoted in 7.3 is checked in Lean too; see Addendum 53 for its statement.

**On paper only:** everything else. In particular the two published theorems that Theorem 54.14 assumes in Lean, the rate in Theorem 54.15, Theorem 54.9 (one flat group), Theorem 54.12 (all signs of the plane problem), Theorem 54.13, the reduction 54.11, sections 2 to 4, section 8, section 9 and **all of section 10 except Theorem 54.25** (so Theorems 54.21 to 54.24 and 54.26 to 54.38, and the table in 10.6). The computer steps of Theorems 54.19 and 54.38 rest on ordinary programs, not on Lean.

## 13. What is quoted
The comparison with the printed statements was made through machine summaries of the texts named in the last column, not page by page. The items T, FK, ST and SA are used in section 10. **When the proofs of section 10 were written and read, these four were quoted from memory.** Afterwards, on 2026-12-25, the texts named were opened with a reading tool and the statements compared, with the result given below.

| theorem | where used | what we looked at |
|---|---|---|
| Grid theorem, Addendum 53 (itself uses the theorem of Hales and Jewett, 1963) | 7.3 | our own, see there |
| H. Davenport, A. Schinzel, *A combinatorial problem connected with differential equations*, Amer. J. Math. (1965), doi 10.2307/2373068: at most 2n − 1 pieces | 54.8 | a survey by M. Klazar (*Generalized Davenport-Schinzel sequences: results, problems, and applications*, 2002), not the original |
| H. Plünnecke (*Eine zahlentheoretische Anwendung der Graphentheorie*, J. Reine Angew. Math. 1970, doi 10.1515/crll.1970.243.171), I. Z. Ruzsa: sums and differences of a set with few sums | step 6b | lecture notes (MIT 18.217, chapter 7, Theorem 7.24) |
| G. A. Freiman, *Foundations of a structural theory of set addition* (AMS, Translations of Mathematical Monographs 37, doi 10.1090/mmono/037); I. Z. Ruzsa, *Generalized arithmetical progressions and sumsets*, Acta Math. Hungar. (1994), doi 10.1007/bf01876039 | step 6b | the same lecture notes, Theorem 7.11; not the originals |
| H. Furstenberg, Y. Katznelson, *An ergodic Szemerédi theorem for commuting transformations*, J. Analyse Math. 34 (1978), 275-291; finite form with a positive whole step t | (item FK) step 6c, 54.18, 54.26, 54.27 | the paper of 1978 itself (opened after the reviews): Theorem B, p. 275, speaks of a subset of Zⁿ of positive upper density and a finite pattern F, and gives a place and a whole number d with the copy d·F in the subset. It is the infinite form, and the statement itself does not say d > 0. The finite form with positive whole d that we use is stated by Fox and Zhao, arXiv 1307.4679, Theorem 2, and by Tao and Ziegler, arXiv 1306.2886, Theorem 1.2 |
| T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28 (2008), 547-594, arXiv math/0601431: Theorem 5.4 and its form for covering numbers, Theorem 6.10 | (item T) 54.26, 54.27 | the arXiv text. **From memory it had been quoted too widely:** the theorem needs a group with a two-sided invariant measure, which the group of the maps z → P + sz does not have. Both readers pointed this out (from memory); the proof above goes through SL₃(R), where the condition holds, as B507 proposed. The covering form also asks for bounded sets, and its constants depend on the bound; both are given here. It yields a left and a right coset, and the proof uses the one that belongs to it |
| E. Szemerédi, W. T. Trotter, *Extremal problems in discrete geometry*, Combinatorica 3 (1983), 381-392: Theorem 2, at most c·N²/k³ lines with at least k of N points, for k ≤ √N | (item ST) 54.27 only | the paper, on Trotter's page. It fits: N = n², k = c·n |
| T. Sanders, *On a non-abelian Balog-Szemerédi-type lemma*, J. Aust. Math. Soc. (2010), arXiv 0912.0306: Theorem 1.2, for finite sets | (item SA) 54.27 only | the arXiv text. It gives powers inside A²A^(−2), for a symmetric set H inside H⁴, as used. Theorem 54.26 does not need it: Lemma 10.8 is proved here |
| A. Balog, E. Szemerédi, *A statistical theorem of set addition*, Combinatorica (1994); W. T. Gowers, *A new proof of Szemerédi's theorem for arithmetic progressions of length four*, GAFA (1998) | method of step 6a, proved here | as quoted in arXiv 0805.3305 (Theorem 2) and 1208.4714 (Theorem A.1) |
| J. Fox, B. Sudakov, arXiv 0706.1920, Theorem 3.1: the form with density on A₁ × B₁ | step 6a, proved here | read partly through machine summaries |
| Lebesgue's density theorem; maximal functions of Hardy and Littlewood and of Doob; Fubini's theorem for Loeb measures (H. J. Keisler, *An infinitesimal approach to stochastic analysis*, Memoirs AMS 297, 1984) | 8.5 | standard, quoted from memory |

## 14. Credit
- **The question** is Bihan's: *Topological degree of sparse polynomial maps*, arXiv 2610.29808, and *Descartes' rule of signs for the topological degree*, arXiv 2611.34336.
- **Order n^(3/2) from below** for edge-disjoint faces of convex 4-polytopes is due to **Nevo, Santos and Wilson**, *Many triangulated odd-dimensional spheres*, Math. Ann. 364 (2016), 737–762, doi 10.1007/s00208-015-1232-x (Corollaries 4.8 and 4.9). Theorems 54.1 and 54.2 give explicit examples of the same order in our two special positions. How they relate to that construction has not been worked out.
- **Faces of one convex shape never overlap in a circle:** H. Edelsbrunner, *An acyclicity theorem for cell complexes in d dimension*, Combinatorica 10 (1990), 251-260. Lemma 7.1 is this fact for our situation.
- **Triangles in 3-space with at most a common corner:** I. Pak, *Quadratically many almost disjoint triangles in three dimensions*, preprint hexagon:2612.06757 (December 2026), has order n² such triangles, which answers a question of Kalai. This is why a bound below n² must use convexity. The pattern of the tracks in section 9 is that of Pak's triangles. Earlier lower bound: Károlyi and Solymosi, Discrete Comput. Geom. 28 (2002).
- The question whether a convex 4-polytope can have order n² facets that are not tetrahedra is Erickson's (1999); it is known to us as quoted by Nevo, Santos and Wilson.
- The tools of section 7.2 are those of Balog, Szemerédi, Gowers, Freiman, Ruzsa, Plünnecke, Furstenberg and Katznelson. Only the way into them (7.1) and out of them (7.3) belongs to this note.
- Section 10.5 uses theorems of Tao, Szemerédi and Trotter, Sanders, and Furstenberg and Katznelson. The proof of Lemma 10.8 follows the method of Sanders and of Croot and Sisask.
- Found with Claude: all proofs, programs and reviews.

## 15. Literature
- *Model problem (54.14):* we found no earlier source; the search was short (one search by meaning in OpenAlex, 20 titles; one in alphaXiv; one on the web; and an earlier search on the general triangle problem). Known bounds for Minkowski sums count all faces and give nothing below n² here (Fogel, Halperin, Weibel 2009; Adiprasito, Sanyal, arXiv 1405.7368).
- *One curve and plane problem (54.10, 54.12), every three members (54.17):* we found no earlier source; the search was very short (one web query of its own and the searches above). Counting how often two kinds of events alternate is a classical tool.
- *P or P′ flat (54.3):* we found no earlier source. Searched: web, alphaXiv, OpenAlex, and by title the 29 papers citing Nevo, Santos, Wilson and the 3 citing Károlyi, Solymosi that OpenAlex lists.
- *Separating hyperplane (54.5), one flat group in general (54.6), one direction uphill (54.7, 54.8), sign reduction (54.11), flat B inside the plane problem (54.13), members that are nearly sums (54.15), few ratios (54.20), tracks (54.18, 54.19), and all of section 10 (54.21 to 54.37):* no literature search has been made for these statements.
- **Not searched for any of them: MathSciNet, zbMATH, Google Scholar,** X, books and theses in full text. "Not found" proves nothing.

## 16. What is not claimed
- **No proof of 1/8**, and nothing about the degree follows directly from this note.
- Not the statement that Addendum 50 needs, about two small groups of points in general (there: two groups of vectors near two directions). The model problem is a special case of it: the hubs have equal ratios (t_x = 1) and the walls are straight. In general the ratios are free, and the walls may bend. Section 10 covers parts of this only; the table in 10.6 says which. **Theorems 54.21 (a), 54.23, 54.25, 54.31 and 54.32 are proved only if one common direction is uphill for all triples, 54.21 (b) only with one such direction for each value of b₁.** Theorems 54.22 and 54.24 do without this, but they say only where the members lie, not how many there are.
- Not the case of one bent side and one ratio without an uphill direction in full: Theorems 54.29, 54.33 and 54.34 need slopes that are spread out in the plane, on few lines, or spread along fixed curved arcs, with no fixed share crowding at one point. Clusters with straight insides and very uneven sets stay open.
- Not the case of two bent sides, with or without an uphill direction: Theorems 54.31 and 54.32 have further conditions, and Theorem 54.38 forbids one small pattern only.
- Not the statement that n points of 4-space have only o(n²) triangular hull faces of which no two share an edge. That stays open.
- No rate for Theorems 54.14 and 54.17. No exponent below 2 is known for the model problem in general, that is without a flat group, an uphill direction or a condition on the slopes.
- Theorem 54.12 speaks about one flat group in one position (across the hyperplanes of the other two). One group exactly in a 2-plane is covered in general by Theorem 54.30, without a useful rate; with a rate only in special positions (54.3 to 54.6, 54.9, 54.12, 54.20 (b)). The general case of one flat group is not reduced to the plane problem.
- Theorem 54.17 needs the hubs on one line (one number t_x for each). Nothing is claimed for other positions.
- The constants 27, 29, 39 and 19 are not best possible.
- The non-convex spheres of Addendum 52 contain order V² edge-disjoint triangles in the position of the plane problem. This is no contradiction: they have no common roofs f and g, and Lemma 5.1 fails there at "p′ − p is ≥ 0 at a and a′". Their triangles also overlap in circles.

## 17. Checks

*Reading of this text.* Reader B545 compared this write-up with its source pages and derived the parts again that nobody had read before. No theorem fell. The repairs are worked in; the repaired sentences and their proofs were then read by one more fresh reader (B560: no theorem fell); the small repairs of that reading, and lines on later Lean checks, have been read again only by the session that put them in. B547 read section 5 with Remark 5.4 (own program over all words of length up to 13).
All readers were Claude. Each read alone and, except where the table says that a reader found the proof, did not write what they read.

| part | readers | programs |
|---|---|---|
| 54.1 | B144; gone through once more in an audit | all triangles of the families at 249, 492 and 1,056 vectors checked with whole numbers, two to three programs |
| 54.2 | B346, B347, B420 | family with a = 1 to 6 (216 members on 36 + 36 + 36), fractions |
| 54.3, 54.4 | steps A and 0 to 3: B240, B241 (the treatment of points not in general position and the count 19·(number of hubs) come from B240 alone); whole theorem: B244, B245 | fractions: 5,465 random shapes with 22,839 full pieces and 27,818 members (B244); grid and lens families to n = 100 (B245); no violation. The examples are far below the bound, so they test the steps, not the size |
| 54.5 | B247 (found it), B248 | 400 shapes, 3,922 faces before and after the change of coordinates: the same |
| 54.6 | B346, B347, B420 | none needed |
| 54.7, 54.8, 54.9 | B356, B357, B520; Theorem 54.7 in signs (+) also B354, B355 | Lemma 5.1: 64,553 cases with fractions, about 875,000 in floating point, 14,154 configurations by B520 with fractions; runs of a wall pair never above 6 (bound 10), in searches with 78 and 45 million trials; controls fail as they must |
| 54.10, 54.12 | B354, B355; the halving step also B349; and B521 | 1,718 configurations with fractions, no failure; Lean: reader B367 |
| 54.11 | B442 (this form), B348 (an earlier form) | none needed |
| 54.13 | B347, B462 | 8,555 members carried over, none lost |
| 54.8, 54.14 in Lean | B369 | statements and the two assumptions compared with the text and with the published theorems; the files compiled again; own Lean file that derives both assumptions from versions for normal cases only |
| 54.14 to 54.16 | B356, B357, B520, each the whole chain | step 3: over 1 million cases (B357), 109,320 with fractions (B520); block step of 54.15: 50,400, 13,271 and 304,758 cases; steps 2 and 4 to 6 by hand only |
| 54.20 | B490, B522 | example with many arcs: fractions, three programs |
| 54.17 | B464, B465, each the whole proof | Facts 1 and 2, Lemmas N, M, V, W, W′ also by the solver z3 with all numbers unknown (for V′ as a whole it gave no answer; its steps by z3, the proof by hand); section 8.5 by hand only |
| 54.21, 54.22 | B500, B501 | floating point only: B500 1,767 configurations, B501 1,575 random ones and 52,539 cases of a hill climb; no violation. This is weak evidence: at most 3 runs were seen where the lemma forbids 5, also in a control. The verdicts rest on the hand reading |
| 54.23, 54.24 | B502, B503 | floating point: Lemma 10.2 in 2,422 cases by B502 and 224 usable cases by B503, no violation; controls without the hypothesis do fail. Weak evidence; the rest by hand |
| 54.25 | B504, B505 | floating point: B504 4,304 systems with 2.29 million pairs of curves, B505 951 systems with 10,895 members and 1.41 million pairs of curves; no violation, never more than 2 crossings. The slots were small, so in these tests the counts and the reduction rest on the hand reading; since then Lean, reader B368 |
| 54.26 to 54.29 | B506, B507 | by hand only, the readers computed nothing (the author of the proof tested Lemma 10.7 in floating point on lattices and random points, n = 144 to 1,296). Lemma 10.8 in this form comes from B506, the way through SL₃(R) from B507; both small repairs were read by nobody but their finder before this text. Lemma 10.9 was quoted from memory by the proof; its proof here was written with this text and read by B549 only, who also found that the word "near" had to be defined with ties |
| 54.31 | B511, B512 | every step by hand again, own exact and floating tests |
| 54.32 | B514, B515 | by hand; own tests. Both found the same wrong error term; repaired |
| 54.33 | B516, B517 | by hand only |
| 54.34, 54.35 | B518, B519 | by hand; one small exact check each. B518 and B519 each gave a counterexample to the first wording (directions fixed before the affine map); repaired |
| 54.36 | B508 (who also wrote the proof out and found the ratio lemma), B510; ratio lemma B510, B517 | by hand; a few exact checks |
| 54.37 | (a) B509 (who wrote the general form), B510; (b), (c) found by B509, read by B510, B517 | by hand; (b): 1,934 random cases, never above the bound |
| 54.38 | B563: conditions derived again by hand, own program, clause by clause comparison with the author's; it corrected the wording (fifth coordinate positive) and found the lemma on splitting hubs, which was derived again by the session that wrote this text | encodings with 4.5 and 4.6 million clauses, proof files accepted by drat-trim (checked twice); controls with real examples |
| 54.30 | B551, B552, each the whole chain; steps 0 and 3 also B550; Theorem 54.30 was added after the reading of this text by B545 to B549 and B560: the proof file is the page that B552 read, with small repairs (B551 read a draft of the same proof); section 10.7 was read by B561 | B551: 4,047 random shapes with 339,603 members, all signs right; the lemmas on pairs and circles with all numbers unknown by the solver z3, (B551, B552 and the author's solver, each with an own set-up); all 362,880 orders of nine times by three programs; B552: own programs for the same, and 732 shapes with a flat group, no failure |
| 54.18 | B351, who found the proof; B545, who derived it again | none needed |
| 54.19 | B352, B353 | own programs written from the text |

*Reading of section 10.* B548 read 10.1 to 10.4, B549 read 10.5 and an earlier form of 10.6, B561 the present 10.6 to 10.8. No theorem of the sources fell, but five sentences of this text were wrong and are repaired: "near" was defined without ties, which made 54.26 and 54.28 false (B549, with a counterexample); 54.22 needs M ≤ n and 54.24 needs n ≥ K; the cell of a had a wrong formula; step (i) of the proof of Theorem J said less than step (iii) uses. The hypothesis of 54.21 (b) is now written out, and Corollary 54.29 treats members with dependent vectors. The repaired sentences and their proofs were then read by one more fresh reader (B560: no theorem fell); the small repairs of that reading, and lines on later Lean checks, have been read again only by the session that put them in.

**The review of 2026-12-25** (readers B520, B521, B522, told to try to break the results): 54.7 to 54.10, 54.12, 54.14 to 54.16 and 54.20 correct. Repairs worked in: the bound of 54.8 is for one chart, twice that in all; no piece of Γ may run along a wall; the progression in step 6b need not be proper; the reason why different vectors give different rays in 7.3; flat w_x in 54.20 (b) need the later stop. B521 also found that 8 runs in place of 10, and so 24 in place of 27, can be had. The short proof is written out in Remark 5.4 and is not used elsewhere.

## 18. Files

- Lean: [../lean-n4-all-shapes/](../lean-n4-all-shapes/README.md), folder `Curve/` for Theorem 54.10, `JThm/` for Theorem 54.25, `MThree/` for Theorem 54.8 and for Theorem 54.14 from two named published theorems, `Grid/` for the grid theorem of Addendum 53. Checksums of these files: `LEAN-FILES.sha256` (check with `sha256sum -c LEAN-FILES.sha256` in this folder).
- `code/tracks/`: Theorem 54.19 (rules, determinants, the 1,427 clauses in `files/track43_small.cnf`, `files/sign_rules.txt`, `files/member_rules.txt`). The unreduced encoding (12 MB) is not included.
- `code/model-problem/`: families and tests for sections 5 to 7. `code/circles-of-three/`: section 8. `code/small-families/`: the search for section 4 and its two largest families. `code/theorem-J/`: a test for section 10.4. `code/one-flat-group/`: solver files for the lemmas behind Theorem 54.30.
- `ONE-FLAT-GROUP.md`: the full proof of Theorem 54.30.
- `THREE-SLOTS.md`: the conditions and results behind Theorem 54.38; `code/three-slots/`: its programs.
- `round-three/`: the full proofs of Theorems 54.31 to 54.37 (four working pages; parts that nobody had read are cut).
- Readers with their own programs: [../reviews-addenda-50-55/](../reviews-addenda-50-55/README.md).
- `SHA256SUMS`.

The programs and families for Theorem 54.1 at 249, 492 and 1,056 vectors, and the large search outputs, are not included.
