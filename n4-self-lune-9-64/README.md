# The constant 9/64: self lune identities, and the reduction of 1/8 to one inequality (2026-12-19)

> **Status:** Lemma 44.1, Proposition 44.3, Lemma 44.4, Theorem 44.5, Corollary 44.6, Theorem 44.7 and Proposition 44.8 were
> cold-reviewed in batch 67 (CONFIRMED; the referee supplied the explicit error constants), with the referee's own exact code
> ([referee/](referee/)). Write-up review: batch 68 (CONFIRMED WITH FIXES, applied). Not peer-reviewed.
>
> *Update 2026-12-19: the constant 9/64 is superseded by 23/168 in the forty-fifth addendum,
> [n4-skip-planes-23-168/](../n4-skip-planes-23-168/README.md). It cuts the extremal profile of §4 (which has b = 0) with the skip
> polygon: 2x ≤ a + lk(Γ,−Γ⁽²⁾) and lk(Γ,−Γ⁽²⁾) ≤ 3b + O(V). (Z) is still open; the forty-fifth addendum, §7, gives the
> sufficient condition (Z″) lk(Γ,−Γ⁽²⁾) ≤ b + o(V²).* *Update 2026-12-20: the forty-sixth addendum,
> [n4-balanced-tilt/](../n4-balanced-tilt/README.md), lowers the constant further to (497 − 5√265)/3072 ≈ 0.13529.*

Forty-fourth addendum. It continues the forty-third ([n4-stick-link-quarter/](../n4-stick-link-quarter/README.md)), whose lune
identity covers lk(A,B) − lk(A,−B) only when A misses B and −B. Here the polygon is linked with its own antipode, which is the degree
itself. Found with Claude: the identities, the apex count and the inequalities below were proposed by Claude Fable 5.2 (round 7) in
reply to our brief and checked by an independent referee, who made every error term explicit.

**In one paragraph.**
1. **On a cyclic 4-polytope with V vertices the topological degree is at most (9/64)·V², for every V** (Corollary 44.6; vertex maps with all 4 × 4 minors nonzero, the setting of Theorem 41.1; a map in general position on the facets reduces to this by a small perturbation, which does not change the degree). This improves
   the constant 3/20 of the thirty-eighth addendum ([n4-heptagon-rate/](../n4-heptagon-rate/README.md)); the conjectured constant is
   1/8 = 8/64.
2. The proof writes 2·lk(Γ,−Γ) through the single lunes at the vertices of Γ, with one correction term z: the linking of Γ with the
   **alternated polygon** Γ̃ (every second vertex replaced by its antipode). It then counts pairs of edges from one apex (Lemma 44.4),
   which ties x = lk(Γ,−Γ), y, z and w̃ into one inequality. A linear combination of real-polygon inequalities gives 9/32 for x.
3. **The constant 1/8 now follows from one inequality, (Z): z ≤ ½·Σ_j B_j + o(V²) for every V-gon, with the o(V²) uniform in Γ** (Theorem 44.7 and §5). (Z) holds on every
   polygon we have tested; it is open.

## 1. Setting

Γ is a closed geodesic V-gon on S³ ⊂ ℝ⁴ with vertices p_1, …, p_V. All 4 × 4 minors of the p_i are nonzero, which is the setting of
D_max in Theorem 41.1. a is the antipodal map. By the fourth addendum ([n4-linking/](../n4-linking/README.md)), the degree of the vertex
map on C(V,4) with these coefficient vectors is ½·lk(Γ, −Γ). By Theorem 41.1 ([n4-two-polygon-bound/](../n4-two-polygon-bound/README.md)),
D_max(V) ≤ κV² for every V, and κ = limsup D_max(V)/V².

**Notation** (Fable's).
- C_j is the oriented great circle through p_j and p_{j+1}. It is cut into the four arcs I_1 = [p_j, p_{j+1}], I_2 = [p_{j+1}, −p_j],
  I_3 = [−p_j, −p_{j+1}] and I_4 = [−p_{j+1}, p_j], all oriented along C_j. So Γ = Σ_j I_1(j) and aΓ = Σ_j I_3(j).
- **Γ̃ := −Σ_j (I_2(j) + I_4(j))** is the geodesic polygon (p_1, −p_2, p_3, −p_4, …) together with its antipode. For V even these are two
  V-gons Γ′ and aΓ′; for V odd they form one 2V-gon.
- P_j is the great 2-sphere through p_{j−1}, p_j, p_{j+1}. Let u and v be the directions at p_j towards p_{j−1} and p_{j+1}.
  - S_j⁺ is the lune of P_j with corners ±p_j that contains the sector (u, v).
  - S_j⁻ is the lune a(S_j⁺), with corner sector (−u, −v) at −p_j.
  - Both are oriented as P_j (so ∂S_j⁺ runs in along C_{j−1} and out along C_j). Since a reverses the orientation of P_j, as oriented
    2-chains S_j⁻ = −a_*(S_j⁺).
  - W_j = S_j⁺ ∪ S_j⁻ is the double lune of the forty-third addendum.
- Γ₁ and Γ̃₁ are small generic perturbations of Γ and Γ̃.
- **x = lk(Γ, −Γ)** (= 2·deg), y = lk(Γ₁, Γ), z = lk(Γ₁, Γ̃) and w̃ = lk(Γ̃₁, Γ̃). The last three depend on the perturbation, but by at
  most O(V) (§3).
- A_j (resp. B_j) is the number of i ∉ {j−2, …, j+1} with p_i and p_{i+1} on opposite sides of P_j (resp. on the same side). So
  A_j + B_j = V − 4.
- a := ½·Σ_j #(Γ₁ ∩ P_j) ≤ ½·Σ_j A_j + 2V and b := ½·Σ_j B_j. Hence a + b ≤ V²/2 exactly. (Here a is a number; aΓ always means the antipodal map applied to Γ.)

## 2. Lune identities

**Lemma 44.1 (lune boundaries).**
- ∂S_j⁺ = (I_4 + I_1)(j−1) + (I_1 + I_2)(j)
- ∂S_j⁻ = −(I_2 + I_3)(j−1) − (I_3 + I_4)(j)

Hence

    ∂Σ_j S_j⁺ = 2Γ − Γ̃,   ∂Σ_j S_j⁻ = Γ̃ − 2aΓ,   Σ_j C_j = Γ + aΓ − Γ̃.

Replacing one vertex p_k by −p_k turns Γ into Γ − ∂S_k⁺.

*Proof.* Compute the boundary of each lune arc by arc. S_j⁻ = −a_*(S_j⁺), because a reverses the orientation of the 2-sphere P_j; this
is where the minus signs in ∂S_j⁻ come from. Then add. ∎

Adding the first two identities gives ½·Σ_j ∂W_j = Γ − aΓ, which is Lemma 43.6 for B = Γ.

**Corollary 44.2.** For a closed polygon A that misses every circle C_j and has no vertex on any P_j:
- Σ_j I(A, S_j⁺) = 2·lk(A,Γ) − lk(A,Γ̃);
- Σ_j I(A, S_j⁻) = lk(A,Γ̃) − 2·lk(A,aΓ);
- Σ_j lk(A, C_j) = lk(A,Γ) + lk(A,aΓ) − lk(A,Γ̃).

The signed crossings of A with the great sphere P_j sum to zero, so each of |I(A, S_j^±)|, |I(A, W_j)| and |lk(A, C_j)| is at most
½·#(A ∩ P_j). This is the alternation argument of Lemma 43.4, which applies to any part of P_j (a lune, a double lune, or a hemisphere bounded by C_j).

**Proposition 44.3 (self identities).** With A = Γ₁:

    2·lk(Γ, −Γ) = z − Σ_j I(Γ₁, S_j⁻),        2y − z = Σ_j I(Γ₁, S_j⁺).

The two edges of Γ at p_j meet S_j⁻ only at its corner p_j, from the opposite sector, so the shared vertices cause no difficulty.
Unlike Theorem 43.5 with a push-off, the first identity is nearly sharp on the records (V odd). There z = −(V−3)/2 (§6), and every
term has |I(Γ₁, S_j⁻)| = (V−3)/2 with the same sign, within 1 of its bound ½·#(Γ₁ ∩ P_j). So |2x − z| = V(V−3)/2 = a − O(V).

## 3. The apex count

**Lemma 44.4 (type count; batch 67's error terms).** Fix a generic apex c ∈ S³. For each of the N₀ = V(V−3)/2 non-adjacent pairs
{i, j} there are unique points q ∈ C_i and q′ ∈ C_j with c on the open short arc qq′. Record which arcs I_α(i) and I_β(j) contain them.
Each pair contributes ε_ij = sgn det(p_i, p_{i+1}, p_j, p_{j+1}) to the total of its type. The cone formula is
join(A,B) = Σ sgn det(α,β)·[c ∈ cone(α,β)] = lk(A, aB). With it, the type totals are:

| types | signed total |
|---|---|
| {1,1} and {3,3} | x/2 each, exactly |
| {1,3} | T₁₃ with \|T₁₃ − y\| ≤ 3V |
| mixed (one of 1, 3 with one of 2, 4) | T_mix with \|T_mix + 2z\| ≤ 12V |
| {2,2}, {4,4}, {2,4} | T_ee with \|T_ee − w̃/2\| ≤ 6V |

The type totals are computed from the unperturbed circles C_i, so they do not depend on the perturbations. Hence two choices of
perturbation change y, z and w̃ by at most 6V, 12V and 24V respectively. Each error comes from edge pairs on equal or neighbouring circles, at most a fixed number per vertex, each counting at most 1. Since
every pair has weight ±1 and exactly one type,

    (III)   |x| + |y| + 2|z| + ½|w̃| ≤ V(V−3)/2 + 21V.

Observed: the excess |x| + |y| + 2|z| + ½|w̃| − V(V−3)/2 is at most 4.5 over random polygons, torus records, screw polygons and
adversarial hill climbs (V ≤ 23).

## 4. The constant 9/64

Two more inequalities come from §2 (mirror so that x ≥ 0; every inequality below is in absolute value, so the mirror costs nothing):
- **(I)** |2x − 2y| = |Σ_j I(Γ₁, W_j)| ≤ a and |2x − z| = |Σ_j I(Γ₁, S_j⁻)| ≤ a (Corollary 44.2 and Proposition 44.3).
- **(II)** |2z − w̃| ≤ 2b + 28V. This is Corollary 44.2's circle identity with A = Γ̃₁. Γ̃₁ crosses P_j at most 2B_j + 8 times, and
  lk(Γ̃₁, Γ + aΓ) = 2z up to 24V. The O(V) term is genuinely needed: on the records b = 0 but |2z − w̃| ≈ V.

**Theorem 44.5.** For every closed geodesic V-gon Γ on S³ whose vertices have all 4 × 4 minors nonzero,

    |lk(Γ, −Γ)| ≤ (9/32)·V² + (67/16)·V.

*Proof.* Let x ≥ 0.
- By (I), |y| ≥ x − a/2 and 2|z| ≥ 4x − 2a.
- By (II), ½|w̃| ≥ |z| − b − 14V ≥ 2x − a − b − 14V.
- Insert these into (III): 8x ≤ N₀ + 3.5a + b + 35V.
- Since 3.5a + b ≤ 3.5(a + b) ≤ 1.75V², we get 8x ≤ V²/2 + 1.75V² + 33.5V, which is the statement. ∎

Without (II) (dropping the ee group), the same argument gives x ≤ (7/24)V² + (9/4)V (from 6x ≤ N₀ + 2.5a + 15V and a ≤ V²/2).

**Corollary 44.6.** κ ≤ 9/64. Hence **|deg| ≤ (9/64)·V² for every V** on C(V,4), with no lower-order term.

*Proof.* By Theorem 44.5, D_max(V) = ½·max|lk(Γ,−Γ)| (fourth addendum; the maximum is over the polygons of vertex maps with all 4 × 4 minors nonzero) ≤ (9/64)V² + O(V). So κ = limsup D_max(V)/V² ≤ 9/64. Theorem 41.1 then gives
D_max(V) ≤ κV² for every V. ∎

The constant improves the thirty-eighth addendum's 3/20 (its bound U38(V) ≤ (3/20)V² + V/20 + 17/5). At a fixed V, ⌊9V²/64⌋ is below
U38(V) at V = 19 and at every V from 22 to 3000 (checked with that addendum's `u7_rate.py`; for example V = 25: 87 against 90). It
equals U38(V) at V = 17, 20 and 21, and is weaker at V ≤ 16 and V = 18. Where the exact maximum is known (V ≤ 17 and V = 19, 21; the
thirty-ninth and fortieth addenda), that is of course better. At the open values V = 18 and 20 the best proved bounds remain 44 (U38)
and 56.

**This method stops at 9/32.** To leading order (O(V) terms dropped), over the constraints (I), (II), (III), a + b ≤ V²/2 and a, b ≥ 0, the largest possible x/V² is exactly 9/32. It is
attained by Fable's profile (x, y, z, ½w̃) = (9, 1, 2, 2)·V²/32 with b = 0, which satisfies all of them with equality. Going further needs
an inequality that cuts off this profile. Fable does not believe the profile is realisable by real polygons (§5).

## 5. What 1/8 now needs

**Theorem 44.7 (Fable's Theorem B).**
- For all V: lk(Γ,−Γ) ≤ V²/4 + ¼·w̃ + O(V), in the orientation with x ≥ 0.
- For V even, with x′ = lk(Γ′,−Γ′) and y′ = lk(Γ′₁, Γ′): x ≤ V²/4 + min(x′, y′) + O(V), and |lk(Γ,−Γ) − lk(Γ′,−Γ′)| ≤ V²/4 + O(V).

*Proof.* (I) gives 2x ≤ a + z, and (II) gives z ≤ b + w̃/2 + 14V; then a + b ≤ V²/2. For V even, Γ′ has the same single lunes, with
budgets B_j + O(1), and Corollary 44.2 applied to Γ′ gives |z − 2x′|, |z − 2y′| ≤ b + O(V). ∎

So x ≤ V²/4 + o(V²) (that is, 1/8 for the degree) holds for every family of polygons Γ whose alternated polygons have w̃ ≤ o(V²).
That includes the torus records, where |w̃| ≤ 5 in our runs.

**Proposition 44.8 (Fable's Prop C).** If some great 2-sphere is crossed by only s edges of Γ, then
|lk(Γ,−Γ)| ≤ V²/4 + sV/2 − s²/4. (Put the apex on that sphere. Types {1,1} and {3,3} are then antipodal pairs of the projected
polygon, and two crossing edges give at most one such pair.) The torus records have s ≈ V − 3, so this is not a general route.

**The missing inequality.**

    (Z)   z ≤ b + ε(V)·V² for every closed geodesic V-gon Γ (all 4 × 4 minors nonzero, orientation with x ≥ 0),

where ε(V) → 0 does not depend on Γ; that is, lk(Γ₁, Γ̃) ≤ ½·Σ_j B_j + o(V²) uniformly.

**(Z) implies κ = 1/8:** 2x ≤ a + z ≤ a + b + o(V²) ≤ V²/2 + o(V²), so the conjectured constant follows from Theorem 41.1 and the record
construction.

Status of (Z):
- **Open.** It holds on every polygon tested: torus records with V ≤ 23, where every B_j = 0 and z = −(V−3)/2; random polygons; and
  hill climbs, where the largest z − b found was −3, and the largest |z| − b from record starts was 4.
- B_j = 0 for every j says that every vertex plane of the alternated polygon supports it. Fable suggests that this forces convexity,
  hence z = O(V), and that (Z) is a quantitative form of that (a Barner-type statement).

## 6. Data and checks

`code/check_self_lune.py` uses exact integers and Fractions, plus the S³ primitives of the forty-third addendum. Its output is in
[logs/check_self_lune.log](logs/check_self_lune.log).
- **Torus records V = 7, 9, …, 21:**
  - x = 2·C(m,2), the conjectured maximum, m = ⌊(V−1)/2⌋;
  - z = −(V−3)/2;
  - w̃ ∈ {−1, …, 5};
  - Σ_j B_j = 0;
  - the excess of (III) is at most 3.
- **300 random polygons, V = 6..13:** both self identities, (I), (II), (III) and Theorem 44.5 held in every case. The largest excess of
  (III) was 1.5.
- **Batch 67's referee** (`referee/scripts/`, written from the definitions with a different lk routine, a cone 2-chain from a generic
  apex):
  - Lemma 44.1's consequences held on 200 unrelated polygons A;
  - the self identities held on about 1,470 random Γ (V = 5–17);
  - type counts with the error bounds above;
  - (III): largest excess 2.0 on random polygons, 1.5 on records V ≤ 23, 3.5 on about 250 screw polygons, 4.5 under hill climbing;
  - (I) and Theorem 44.7 were never violated under hill climbing;
  - Proposition 44.8 held on 300 polygons with small s.

## 7. Not claimed, and corrections to the round-7 text

- **Fable's "classification" is false for V even.** It said that cycles on ∪C_j modulo lune boundaries have rank 1, generated by
  Γ + aΓ.
  - For V even the lune boundaries satisfy Σ_j (−1)^j(∂S_j⁺ − ∂S_j⁻) = 0, so the quotient has rank 2.
  - For V odd the statement holds over ℚ, but over ℤ the generator is Γ, not Γ + aΓ, and Γ − aΓ is 2-torsion.
  - Nothing above uses it.
- Fable's flip identity had the opposite sign. Lemma 44.1 states the corrected version.
- Fable's predicted values for the screw polygons p_k = (e^{2πiαk/V}, e^{2πiβk/V}) hold only for β = α − 1. For example, V = 21 with
  (α,β) = (5,3) gives x = 6, not 15. They are not used.
- (Z), and with it the constant 1/8, remain open.

## 8. Literature

The lune and double-wedge identities are those of the forty-third addendum: the polygonal form of the tangent-line formula of Pohl
(1968) and Montesinos Amilibia–Nuño Ballesteros (math/9906015); see §6 there. Γ ∪ −Γ is the lift of a polygon γ in ℝP³, and x is
its self-linking coefficient sl(γ) in the sense of J. Viro (Drobotukhina), *Linking number in a projective space as the degree of a
map*, arXiv math/0405364 (Uppsala U.U.D.M. Report 1998:29), §6: the linking number of the two lifts (as in the fourth addendum, §7).
Fable reads z, after a small perturbation (γ and the alternated polygon γ′ share every second vertex), as a projective linking number
of γ with γ′. We have not checked that reading. For V odd, γ′ is not null-homologous in ℝP³. We know of no earlier bound on the degree constant below the thirty-
eighth addendum's 3/20. No literature search specific to this addendum was made beyond those cited.

## 9. Reviews and attribution

| Review | Scope | Verdict |
|---|---|---|
| Batch 67 (cold, own code) | Lemma 44.1, Proposition 44.3, Lemma 44.4 with explicit errors, (I), (II), Theorem 44.5, the 7/24 version, Theorem 44.7, Proposition 44.8, Corollary 44.6 via Theorem 41.1 | CONFIRMED; corrections in §7 |
| Batch 68 (write-up review) | this README, code, logs, referee scripts (spot-run) | CONFIRMED WITH FIXES (15 fixes, applied) |

Lemma 44.1, Proposition 44.3, Lemma 44.4, Theorems 44.5 and 44.7 and Proposition 44.8 were proposed by Claude Fable 5.2 (round 7). The
explicit constants (3V, 12V, 6V, 21V, 28V, 67/16), the step from κ ≤ 9/64 to the bound for every V through Theorem 41.1, and
the corrections in §7 are the batch-67 referee's. The extremal profile (9, 1, 2, 2)·V²/32 is Fable's. The referee checked that it
meets every constraint with equality, so 9/32 is the optimum of the method. The reports use Fable's names: Lemma 1 = Lemma 44.1 with Corollary 44.2, Lemma 2 = Lemma 44.4, Theorem A
= Theorem 44.5, Theorem B = Theorem 44.7, Prop C = Proposition 44.8.

## 10. Files

| Path | Content |
|---|---|
| `code/check_self_lune.py` | exact checks (§6); run `python3 -I check_self_lune.py` from `code/`. It imports `../../n4-stick-link-quarter/code/check_identities.py` |
| `logs/check_self_lune.log` | its output |
| `referee/REPORT-batch67.md` | the cold review |
| `referee/REPORT-batch68-writeup.md` | the write-up review |
| `referee/scripts/` | the referee's code, run scripts and logs: `core.py` primitives, `selfq.py` (all quantities of one polygon), `t0_lk.py`, `t1_ident.py`, `t2_classif.py`, `t3_families.py`, `t4_climb.py`, `t5_even_propC.py`, `t6_lemma1_generalA.py`; `runA.sh`, `runB.sh` (the hill climbs); logs `climbA.log`, `climbB.log`, `t1_big.log`, `t1_seed2–4.log`, `t3_screw.log`. Run from `referee/scripts/` with `PYTHONPATH=. python3 …` (not with `-I`, which ignores PYTHONPATH). The report keeps the referee's working path (/home/claude/review67/work/ is `referee/scripts/` here) |
| `SHA256SUMS` | checksums of every file |
