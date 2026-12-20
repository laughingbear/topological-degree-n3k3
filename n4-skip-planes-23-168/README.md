# The constant 23/168: the skip polygon, and a linking bound by crossings with planes (2026-12-19)

> **Status:** cold-reviewed in three batches, each with the referee's own exact code ([referee/](referee/)):
> - batch 69: Proposition 45.1 and Proposition 45.9(b);
> - batch 70: Lemmas 45.2 and 45.3, Proposition 45.9(a);
> - batch 71: Lemma 45.4, Corollary 45.5, Theorems 45.6 and 45.7, and the exact LP certificate.
>
> All were CONFIRMED. Literature check P586. Write-up review: batch 72 (CONFIRMED WITH FIXES, applied). Not peer-reviewed.
>
> *Update 2026-12-20: the constant 23/168 is superseded by (497 − 5√265)/3072 ≈ 0.13529 in the forty-sixth addendum,
> [n4-balanced-tilt/](../n4-balanced-tilt/README.md). It replaces the extra-sphere term of Lemma 45.4 by a shadow term (Fable's
> Theorem S) and uses one tilted vertex plane for both halves: |x₂| ≤ 2b + 6b²/V² + O(V). (Z″) is still open.*

Forty-fifth addendum. It continues the forty-fourth ([n4-self-lune-9-64/](../n4-self-lune-9-64/README.md)), whose notation is used
throughout. Found with Claude:
- Lemmas 45.2–45.4, Corollary 45.5, Theorem 45.6 and Proposition 45.9 were proposed by Claude Fable 5.2 (rounds 8–10) in reply to
  our briefs, except Lemma 45.3(a), which is the batch-69 referee's;
- Proposition 45.1 is the batch-69 referee's;
- the LP optimum and its certificate are the batch-71 referee's.

**In one paragraph.**
1. **On a cyclic 4-polytope with V vertices the topological degree is at most (23/168)·V², for every V** (Corollary 45.8; the
   setting of Theorem 41.1).
   - 23/168 ≈ 0.13690. This improves the constant 9/64 ≈ 0.14063 of the forty-fourth addendum.
   - The conjectured constant is 1/8 = 0.125. Bihan's general bound (Theorem 2 of arXiv:2611.34336, whose N is our V) gives
     V(V−3)/4 here, i.e. constant 1/4.
2. The new ingredient is the **skip polygon** Γ⁽²⁾ = Σ_j [p_{j−1}, p_{j+1}]. An exact alternation argument gives
   2·lk(Γ,−Γ) ≤ a + x₂, with x₂ = lk(Γ, −Γ⁽²⁾) (Proposition 45.1).
3. For V even, Γ⁽²⁾ is the union of two V/2-gons, the half-polygons through the even and the odd vertices. A general bound for
   the linking number of a polygon with any other polygon applies to each half (Lemma 45.4). It is half the number of crossings
   with great spheres through the polygon's edges, plus an extra term: n/2 times the crossings with one further sphere. With these, x₂ ≤ 3·½Σ_j B_j + O(V) (Theorem 45.6).
4. One line of linear programming then cuts the extremal profile of the forty-fourth addendum, whose budget b = ½Σ_j B_j is 0.
5. 1/8 would follow from x₂ ≤ ½Σ_j B_j + o(V²) (§7); that is open.

## 1. Setting and notation

As in the forty-fourth addendum, §1:
- Γ is a closed geodesic V-gon on S³ with vertices p_1, …, p_V (indices mod V), all 4 × 4 minors nonzero;
- **x = lk(Γ, −Γ)** = 2·deg;
- P_j is the great 2-sphere through p_{j−1}, p_j, p_{j+1};
- A_j and B_j count the non-adjacent edges of Γ crossing and not crossing P_j, so A_j + B_j = V − 4;
- a = ½·Σ_j #(Γ₁ ∩ P_j) for a small generic perturbation Γ₁, so a ≤ ½ΣA_j + 2V;
- b = ½·Σ_j B_j, and a + b ≤ V²/2;
- −X denotes the antipodal image a_*X of X, as an oriented chain.

New notation:
- Δ_j is the spherical triangle (p_{j−1}, p_j, p_{j+1}) ⊂ P_j. Its boundary is ∂Δ_j = e_{j−1} + e_j − f_j, with e_j = [p_j, p_{j+1}]
  and f_j = [p_{j−1}, p_{j+1}].
- **Γ⁽²⁾ = Σ_j f_j** is the skip polygon, and **x₂ = lk(Γ, −Γ⁽²⁾)**. Γ and −Γ⁽²⁾ are disjoint for generic vertices, so no
  push-off is needed.
- For V odd, Γ⁽²⁾ is the single V-gon (p_1, p_3, p_5, …).
- For V even, Γ⁽²⁾ = Γ_ev + Γ_od, the V/2-gons through the vertices of even and of odd index. f_j is an edge of the half that
  does not contain p_j.
- For a closed polygon H, x(H) = lk(H, −H). Set **σ = x(Γ_ev) + x(Γ_od)** for V even, and σ = x(Γ⁽²⁾) for V odd.
- **μ_j = min(A_j, B_j)**. Note Σ_j μ_j ≤ min(ΣA_j, ΣB_j) ≤ 2·min(a, b).
- β_j is the number of edges of the half-polygon containing f_j (V even), or of Γ⁽²⁾ (V odd), that cross P_j strictly. Edges
  with an endpoint on P_j are not counted.

## 2. The skip inequality

**Proposition 45.1 (batch 69).** |x₂ − 2x| ≤ a. Hence, in the orientation with x ≥ 0, **2x ≤ a + x₂**.

*Proof.*
1. For every j, ∂Δ_j = e_{j−1} + e_j − f_j. Over all j, the e's cover each edge of Γ twice and the f's give Γ⁽²⁾, so
   Σ_j ∂Δ_j = 2Γ − Γ⁽²⁾. The antipodal map preserves the orientation of S³ (det(−I₄) = +1) and commutes with ∂, so
   Σ_j ∂(−Δ_j) = 2(−Γ) − (−Γ⁽²⁾).
2. Hence Σ_j I(Γ₁, −Δ_j) = ±(2·lk(Γ₁, −Γ) − lk(Γ₁, −Γ⁽²⁾)) = ±(2x − x₂). Moving Γ₁ to Γ changes neither term, because Γ₁ stays
   away from −Γ and from −Γ⁽²⁾.
3. Γ₁ crosses the great sphere P_j with as many + as − signs, so |I(Γ₁, R)| ≤ ½·#(Γ₁ ∩ P_j) for any region R ⊂ P_j. This is the
   alternation argument of Lemma 43.4 and Corollary 44.2. Summing over j gives the claim. ∎

## 3. Skip splitting

**Lemma 45.2 (skip splitting; Fable round 9).**
- V even:
  - **(S1)** x₂ = σ + m∥, with m∥ = Σ_{j odd} I(Γ_ev, −Δ_j) + Σ_{j even} I(Γ_od, −Δ_j);
  - (S2) x₂ = 2·lk(Γ_ev, −Γ_od) + m×, with the parities exchanged in m×.
- V odd: **(S3)** x₂ = ½·x(Γ⁽²⁾) + ½·Σ_j I(Γ⁽²⁾, −Δ_j).

The index convention is that j odd means f_j ∈ Γ_ev.

*Proof.* Σ_{j odd} ∂Δ_j = Γ − Γ_ev and Σ_{j even} ∂Δ_j = Γ − Γ_od, because the pairs {e_{j−1}, e_j} over one parity of j partition the
edges of Γ. So Γ = Γ_ev + Σ_{j odd}∂Δ_j. Then

lk(Γ, −Γ_ev) = x(Γ_ev) + Σ_{j odd} lk(∂Δ_j, −Γ_ev) = x(Γ_ev) + Σ_{j odd} I(Γ_ev, −Δ_j),

using lk(∂Δ, C) = I(C, Δ) and I(−C, Δ) = I(C, −Δ). Add the same identity for Γ_od to get (S1). (S2) uses the other parity, and
(S3) uses Σ_j ∂Δ_j = 2Γ − Γ⁽²⁾.

No push-off is needed. The half-polygon meets P_j only in transversal crossings and in its edge f_j ⊂ Δ_j (for V odd, Γ⁽²⁾ also
touches P_j at p_j). Neither f_j nor p_j meets −Δ_j, so every intersection with −Δ_j is transversal. ∎

**Lemma 45.3 (budget and alternation; Fable round 9).**
- (a) The skip edge f_i crosses P_j if and only if exactly one of e_{i−1}, e_i does.
- (b) Hence β_j ≤ μ_j for V even. For V odd, Γ⁽²⁾ meets P_j transversally at most 2μ_j times.
- (c) |m∥|, |m×| ≤ ½Σ_j μ_j + V/2 for V even, and |Σ_j I(Γ⁽²⁾, −Δ_j)| ≤ Σ_j μ_j + V for V odd.

*Proof.*
- (a) f_i, e_{i−1} and e_i span a triangle, and a plane meets the boundary of a triangle an even number of times.
- (b) For V even, the pairs {e_{i−1}, e_i} belonging to the edges of one half-polygon are disjoint. A crossing skip edge uses one
  crossing and one non-crossing edge of Γ, so there are at most min(A_j, B_j) crossings. Pairs containing an edge adjacent to P_j
  give only touches at p_{j±1}, or f_j ⊂ P_j itself. For the other half (used in m×), the pairs {e_{i−1}, e_i} with i ≢ j
  (mod 2) other than f_{j±1} partition the V − 4 non-adjacent edges, and f_{j±1} only touch P_j at p_j. So it also crosses P_j at
  most μ_j times, and removing p_j leaves a single arc. For V odd, the A/B pattern along the cyclic sequence of edges changes at most
  2·min(A_j, B_j) times.
- (c) The half-polygon minus P_j is a single arc (two arcs for V odd), and its crossings with P_j alternate in sign. So the signed
  count over the region −Δ_j ⊂ P_j is at most ⌈β_j/2⌉ ≤ ½μ_j + ½ (respectively μ_j + 1). Sum over j. ∎

The bounds in (c) are sharp. Equality holds on the even screws (V/2 − 1, V/2 − 2) with V ≥ 10, where m∥ = −V and ½Σμ_j = V/2, and on
screw(7; 2, 1).

## 4. A linking bound by crossings with great spheres

**Lemma 45.4 (Lemma Q; Fable round 10).** Let H = (v_1, …, v_n) be a closed geodesic polygon in S³ with edges h_j = [v_j, v_{j+1}].
- For each j, let S_j be any great 2-sphere containing h_j, and let S_0 be any further great 2-sphere.
- Let K be a closed polygon disjoint from H, in general position.
- Let c_j(K) and c_0(K) be the numbers of edges of K crossing S_j and S_0.

Then

    |lk(H, K)| ≤ ½·Σ_j c_j(K) + (n/2)·c_0(K).

*Proof.*
1. Put C_j = S_{j−1} ∩ S_j, a great circle through ±v_j. Put G_j = S_j ∩ S_0, {±y_j} = C_j ∩ S_0 and {±z_j} = C_j ∩ C_{j+1}.
2. Each open half of C_j starting at v_j contains exactly one of ±y_j and one of ±z_j. So exactly one of the two arcs from v_j to
   the first y-point contains a z-point. Let γ_j ⊂ C_j be the arc from v_j to that first y-point y′_j which contains no z-point.
   Then γ_j ∩ γ_{j+1} ⊂ C_j ∩ C_{j+1} = {±z_j}, so consecutive γ's are disjoint.
3. Let g_j ⊂ G_j be an arc from y′_j to y′_{j+1} that avoids the point h_j ∩ S_0, if there is one.
4. The closed curve h_j + γ_{j+1} − g_j − γ_j lies in S_j and is simple:
   - h_j and γ_j lie on great circles that meet only at ±v_j, and γ_j is shorter than π;
   - γ_j meets S_0 only at y′_j;
   - g_j avoids h_j.
   So it bounds an embedded disc Q_j ⊂ S_j.
5. The γ's cancel in pairs, so Σ_j ∂Q_j = H − Y with Y = Σ_j g_j, a closed curve in S_0. Y bounds a 2-chain Y_0 in S_0 whose
   multiplicity at a point is a winding number w. Then ∂(ΣQ_j + Y_0) = H, and lk(H, K) = Σ_j Q_j·K + Y_0·K.
6. K crosses each great sphere S_j equally often in each direction, and Q_j has multiplicity 1. So |Q_j·K| ≤ c_j(K)/2.
7. A short or half great circle in S_0 crosses each G_j at most once. So |w(y) − w(y′)| ≤ n for any two points of S_0.
8. Pair the crossings of K with S_0 into c_0/2 pairs of opposite sign. Then |Y_0·K| ≤ (n/2)·c_0(K). ∎

The construction is purely homological: overlaps between different discs Q_k do no harm. In small cases the bound is attained
exactly (batch 71).

**Corollary 45.5 (a stable hemisphere lemma).** Let H be as above, with S_j any great spheres through its edges. Let β_j be the number of edges of H crossing S_j strictly, and let t be the largest number of edges of H with an endpoint on a single S_j (t ≤ 3 when the S_j are as in §1 and H is a half-polygon). Then

    |lk(H, −H)| ≤ ½·Σ_j β_j + (n/2)·min_j β_j + t·n ≤ Σ_j β_j + t·n.

*Proof.* Apply Lemma 45.4 with K a small perturbation of −H, and S_0 a small perturbation of S_m, where m minimises β_m.
The antipodal map preserves each S_j, so −H crosses S_j β_j times. The touching edges add at most t crossings to each S_j and to
S_0. ∎

Corollary 45.5 is a stable form of the hemisphere argument (Fable's "stable Theorem C"). If no edge of H crosses any S_j
strictly (β ≡ 0), then for generic spheres, as in the proof of Proposition 45.9(b), H lies in an open hemisphere and x(H) = 0.
In general |x(H)| is bounded by the number of strict crossings, up to t·n.

## 5. The skip polygon is controlled by b

**Theorem 45.6.**
- V even: |σ| ≤ Σ_j μ_j + 3V and **|x₂| ≤ (3/2)·Σ_j μ_j + (7/2)V ≤ 3b + (7/2)V**.
- V odd: |x(Γ⁽²⁾)| ≤ Σ_j μ_j + V·min_j μ_j + 5V and **|x₂| ≤ (3/2)·Σ_j μ_j + 3V ≤ 3b + 3V**.

*Proof.*
- V even: apply Corollary 45.5 to Γ_ev with S_j = P_j (j odd, which contain its edges f_j), and to Γ_od with the P_j for j even.
  - Here n = V/2 and t = 3: the edges f_j and f_{j±2} touch P_j.
  - By Lemma 45.3(b), β_j ≤ μ_j.
  - So |σ| ≤ ½Σμ_j + (V/4)(min_odd μ + min_even μ) + 3V ≤ Σμ_j + 3V.
  - Add |m∥| from Lemma 45.3(c) and use (S1).
- V odd: the same with Γ⁽²⁾, n = V and t = 5 (f_j, f_{j±2} and the two skip edges at p_j). Here β_j ≤ 2μ_j. Then use (S3)
  and Lemma 45.3(c).
- Finally Σμ_j ≤ ΣB_j = 2b. ∎

The odd-V constant is needed. On the torus records β ≡ μ ≡ 0 but |x(Γ⁽²⁾)| = V − 3 (§9).

## 6. The constant 23/168

**Theorem 45.7.** For every closed geodesic V-gon Γ on S³ whose vertices have all 4 × 4 minors nonzero,

    |lk(Γ, −Γ)| ≤ (23/84)·V² + (101/28)·V.

*Proof.* Mirror so that x ≥ 0, and let N₀ = V(V−3)/2.
- Theorem 44.5's proof gives 8x ≤ N₀ + 3.5a + b + 35V.
- Proposition 45.1 and Theorem 45.6 give 2x ≤ a + x₂ ≤ a + 3b + 3.5V.
- Four times the first plus five times the second: 42x ≤ 4N₀ + 19(a + b) + 157.5V ≤ (2V² − 6V) + 9.5V² + 157.5V = 11.5V² + 151.5V. ∎

**Corollary 45.8.** κ ≤ 23/168. Hence **|deg| ≤ (23/168)·V² for every V** on C(V,4), with no lower-order term.

*Proof.* D_max(V) = ½·max|lk(Γ, −Γ)| ≤ (23/168)V² + O(V), so κ ≤ 23/168. Theorem 41.1 then gives D_max(V) ≤ κV² for every V. ∎

**This combination is optimal for these inequalities.** Drop the O(V) terms and keep only:
- (I), (II), (III) of Addendum 44;
- a + b ≤ V²/2 and a, b ≥ 0;
- |x₂ − 2x| ≤ a;
- |x₂| ≤ 3b.

The largest possible x/V² is then exactly 23/84. It is attained at (x, y, z, ½w̃, a, b, x₂) = (23, 3, 6, 4, 40, 2, 6)/84. That
point meets every constraint, and the dual combination above certifies the bound (both checked in exact Fractions).

Under the same leading-order constraints, the constant would improve with a smaller factor C in x₂ ≤ C·b (batch-70 LP):

| C | resulting κ |
|---|---|
| 3 | 23/168 |
| 2 | 7/52 |
| 1.5 | 19/144 |
| 1 | 1/8 |

## 7. What 1/8 needs

**(Z″)** x₂ ≤ ½·Σ_j B_j + o(V²), uniformly in Γ.

By Proposition 45.1 this gives 2x ≤ a + b + o(V²) ≤ V²/2 + o(V²), hence κ ≤ 1/8, and so κ = 1/8 by the torus records. In the language of §5, two steps are missing:
1. **Removing the term (n/2)·min β from Corollary 45.5** in the half-polygon application. Fable's GUESS is that
   |x(H)| ≤ ½Σβ_j + O(n). That alone would give C = 2, i.e. 7/52.
2. **Merging the discs Q_j with the triangles Δ_j**, which share the edge f_j and the plane P_j, so that each plane is charged
   once. This would give x₂ ≤ ½Σμ_j + O(V) ≤ b + O(V), hence 1/8. It is only a SKETCH: the merged pentagons can fail to be simple.

The data support both. Under adversarial hill climbing:
- |σ| − ½Σμ stayed at most −16 at V = 40;
- |x(H)| − ½Σβ stayed at most −41 at V = 32;
- x₂ − ½Σμ stayed at most −35 at V = 24.

Over batch 69's 77 logged polygons (records, random polygons and stored optima) the largest x₂ − b was +1.

## 8. Two cases where (Z″) is already proved

**Proposition 45.9 (Fable rounds 8 and 9; batches 69 and 70).**
- (a) V even, with Γ_ev and Γ_od each in some open hemisphere (the two may differ): x(Γ_ev) = x(Γ_od) = 0, so x₂ = m∥,
  |x₂| ≤ ½Σμ_j + V/2 ≤ b + V/2, and x ≤ V²/4 + O(V).
- (b) V even with every B_j = 0: then the alternated polygon (p_1, −p_2, p_3, …) lies in an open hemisphere, x₂ = 0 exactly, and
  x ≤ V²/4.

*Proof.*
- (a) A polygon in an open hemisphere bounds a geodesic cone inside that hemisphere, and the cone misses the antipodal polygon. Then
  use (S1) and Lemma 45.3.
- (b) For U = alt(Γ), B_j(Γ) = 0 says that every vertex of U other than u_{j−1}, u_j, u_{j+1} lies strictly on one side of P_j. A
  line in the cone over U would lie in every P_j, and generically four consecutive P_j meet only in 0. So U lies in an open
  hemisphere. The vertices of Γ_od and of −Γ_ev are vertices of U, and an open hemisphere is geodesically convex, so both lie in
  U's hemisphere and (a) applies. B ≡ 0 makes every crossing count in Lemma 45.3 vanish, so x₂ = 0 exactly, and
  Proposition 45.1 gives 2x ≤ a ≤ V(V−4)/2 + 2V = V²/2. ∎

## 9. Data and checks

`code/check_skip_planes.py` uses exact integers and Fractions. It imports the S³ primitives of the forty-third addendum and the
perturbed quantities and checks of the forty-fourth. Its output is in [logs/check_skip_planes.log](logs/check_skip_planes.log).
- **Torus records V = 7, 9, …, 21:**
  - x = 2·C(m,2) = (V−1)(V−3)/4 with m = (V−1)/2;
  - x₂ = −(V−3)/2 and x(Γ⁽²⁾) = −(V−3);
  - the triangle term Σ_j I(Γ⁽²⁾, −Δ_j) = 0, and Σμ_j = b = 0.
- **Even screws (V/2 − 1, V/2 − 2), V = 8..20:** σ = 4 and m∥ = −V for V ≥ 10 (σ = 0, m∥ = −4 at V = 8), Σμ_j = V and b = V/2.
  Lemma 45.3(c) is attained for V ≥ 10.
- **400 random polygons, V = 6..16:**
  - (S1) and (S3) of Lemma 45.2 hold exactly, with the signs as stated. The code fixes the sign of the triangle term on the first
    instance of each parity, requires it everywhere, and asserts that it is +1 for both ((S2) was checked in batch 70);
  - Lemma 45.3, Corollary 45.5 (with the vertex planes), Theorem 45.6, Proposition 45.1 and Theorem 45.7 held in every case,
    together with all of Addendum 44's checks;
  - the largest excess over Theorem 45.6 was −21.
- **The leading-order LP point and the dual certificate** are checked in Fractions.

The referees' code is independent and in `referee/scripts69/`, `scripts70/`, `scripts71/`.
- **Batch 69:** Proposition 45.1 and the skip-lune identities on 601 polygons.
- **Batch 70:** Lemmas 45.2–45.3 on 403 polygons plus climb optima and doubled records. Proposition 45.9(a) on 350 samples
  and about 30 constrained climbs; (b) on 202 band polygons.
- **Batch 71:**
  - Theorem 45.6 and Corollary 45.5 on 3094 polygon instances;
  - **Lemma 45.4 on 17,334 instances, including adversarially minimised spheres.** These were built exactly by qlib.py, with the
    chain identity lk = ΣQ_j·K + Y_0·K, the simplicity of every ∂Q_j, and both partial bounds verified;
  - the LP optimum with a rational dual certificate and primal point.

There were 0 failures throughout.

## 10. Not claimed, and corrections to the Fable texts

- (Z″) and the constant 1/8 remain open, as do the two steps of §7.
- Round 9 guessed (its GUESS 7) that for V odd the condition B ≡ 0 is non-empty and blocks the hemisphere argument. The first part is right, but
  the polygon in question is the torus record reparametrised. Its alternated polygon is not centrally symmetric and lies in an open
  hemisphere (batch 70, V = 7..17).
- Round 9's §4 said that a counterexample to (Z″) needs both half-polygons far from hemispherical. Only σ ≥ cV² follows, i.e. one
  half (batch 70). It also said that a counterexample needs b below roughly (9/64)V². That is unjustified: only b − a < σ follows
  (batch 70).
- Round 9 proposed adding σ and an analogous τ as LP variables. That cannot cut the 9/64 profile: the optimum is
  min(9/32, 1/4 + c/2) for |σ| ≤ cV² (batch 70). The useful observation was that the profile has b = 0, so any bound x₂ ≤ C·b cuts it.
- Round 9 used a = ½ΣA_j, while Proposition 45.1 uses the perturbed a ≤ ½ΣA_j + 2V. The difference is O(V), and §6 uses the
  perturbed a throughout.
- Round 10 stated the odd-V case as conditional on a round-9 bound. That bound is Lemma 45.3(c), which is proved.

## 11. Literature

A literature check was made for this addendum (P586, [referee/LITCHECK-P586.md](referee/LITCHECK-P586.md)).
- **Lemma 45.4 and Corollary 45.5: not found.** Bounding a linking number by intersections with a spanning surface is standard,
  and flat or triangulated spanning surfaces of polygons are studied (J. Hass and J. C. Lagarias, *The minimal number of triangles
  needed to span a polygon embedded in ℝ^d*, arXiv:math/0211364, in *Discrete and Computational Geometry*, Springer 2003,
  pp. 509–526). We found neither the edge-sphere discs with the S_0 term nor a bound on lk(H, −H) by crossing counts.
- The antipodal self-linking lk(K, −K) of curves in S³ appears, for smooth curves and without such an upper bound, in R. Enomoto,
  Y. Kitagawa and M. Umehara, arXiv:2612.15986 (for frame-lifts of smooth spherical curves). See also the forty-fourth addendum, §8 (Viro), and D. DeTurck and H. Gluck,
  arXiv:0802.0320.
- **The constant.** Bihan's Theorem 2 (F. Bihan, *Descartes' rule of signs for the topological degree*, arXiv:2611.34336) gives
  |deg| < ½·M(4, V) = V(V−3)/4 on C(V,4) (its N = n + k + 1 is our V; for V ≥ 9 the minimum in Theorem 2 is M(4, V)), a quadratic bound with constant 1/4. The constants 3/20 (thirty-eighth addendum) and
  9/64 (forty-fourth) improved it. We know of no other bound with constant below 1/4.
- Background: F. Bihan, arXiv:2610.29808.

## 12. Reviews and attribution

| Review | Scope | Verdict |
|---|---|---|
| Batch 69 (cold, own code) | Fable round 8 and an Opus pass. Proposition 45.1 (the referee's own), Proposition 45.9(b) | CONFIRMED |
| Batch 70 (cold, own code) | Fable round 9: Lemmas 45.2–45.3, Proposition 45.9(a), the LP table | CONFIRMED; corrections in §10 |
| Batch 71 (cold, own code) | Fable round 10: Lemma 45.4, Corollary 45.5, Theorem 45.6, the odd case, Theorem 45.7 and its exact LP certificate | CONFIRMED, no gap |
| P586 (literature) | Lemma 45.4, Corollary 45.5, the constant | see §11 |
| Batch 72 (write-up review) | this README, code, logs, literature, referee scripts (spot-run) | CONFIRMED WITH FIXES (12 fixes, applied) |

Attribution:
- **Claude Fable 5.2:** Lemma 45.2, Lemma 45.3 and Proposition 45.9(a) (round 9); Lemma 45.4, Corollary 45.5 and Theorem 45.6
  (round 10); Proposition 45.9(b) is round 8's Theorem C.
- **The batch-69 referee:** Proposition 45.1, Lemma 45.3(a) and the skip-lune bounds.
- **The batch-70 referee:** x₂ = 0 exactly in Proposition 45.9(b), the LP table in x₂ ≤ C·b and the observation that the 9/64 profile has b = 0.
- **The batch-71 referee:** the exact optimum 23/84, its certificate and primal point, and the constant 101/28.

The reports use Fable's names: Lemma S = Lemma 45.2, the budget lemma = Lemma 45.3, Lemma Q = Lemma 45.4, Q′ = Corollary 45.5,
Theorem H = Theorem 45.6, Theorem E = Proposition 45.9(a), Theorem C = Proposition 45.9(b).

## 13. Files

| Path | Content |
|---|---|
| `code/check_skip_planes.py` | exact checks (§9). Run `python3 -I check_skip_planes.py` from `code/`. It imports `../../n4-stick-link-quarter/code/check_identities.py` and `../../n4-self-lune-9-64/code/check_self_lune.py` |
| `logs/check_skip_planes.log` | its output |
| `referee/REPORT-batch69.md`, `REPORT-batch70.md`, `REPORT-batch71.md` | the cold reviews |
| `referee/LITCHECK-P586.md` | the literature check |
| `referee/REPORT-batch72-writeup.md` | the write-up review |
| `referee/scripts69/`, `scripts70/`, `scripts71/` | the referees' code, logs and climb optima. Run from inside each folder with `PYTHONPATH=. python3 …`. The reports keep the referees' working paths (/home/claude/reviewNN/work/ is `referee/scriptsNN/` here) |
| `SHA256SUMS` | checksums of every file |
