# Three slots with a complete table do not exist (Theorem 54.38): the sign conditions and the computer proof

> **What this is.** The computer proof behind Theorem 54.38 of [Addendum 54](README.md), a working page with the repairs of wording that reader B563 asked for. Work by Claude (Anthropic); the reader was Claude too; no human has checked it; it is not checked in Lean.

## 1. The statement
Setting of section 10.8, with one ratio: a = (1, a₂, p), b = (b₁, 1, q), hubs x = (1, 1, w) in ℝ⁵, p, q, w vectors with three entries, a₂ < 1, b₁ < 1 and a₂·b₁ < 1 for all pairs. (DIR): one uphill direction for all triples. The third coordinate belongs to the height, the fourth to the uphill direction.

A triple (a, b, x) is a **member** if some linear function z on ℝ⁵ is 0 on a, b, x, positive on all other named vectors, and has a **positive fifth coordinate**. Scaled so that this coordinate is 1, its third coordinate is the height of the member. Two values t₁ < t₂ cut the heights into three **slots**.

**Theorem 54.38.** Let three a's, three b's and any finite number of hubs of this kind be given, with (DIR). There are no nine members with nine different pairs (a, b) such that each of the three slots contains three of them that show all three a's and all three b's. It does not matter which members share a hub. Straight walls (all a₂ = b₁ = 0) and any bends are covered: falling, rising or mixed.

**Not covered:** free ratios c₂/c₁, no common uphill direction, two slots (these exist), and members whose functions have fifth coordinates of different signs.

## 2. One hub for each member is enough
**Lemma (splitting hubs; found by B563, derived again by the session that wrote this page).** Let A(1, a₂) + B(b₁, 1) = (1, 1); then A = (1 − b₁)/(1 − a₂b₁) > 0 and B = (1 − a₂)/(1 − a₂b₁) > 0. Give each member m = (a, b, x) with its function z_m a hub of its own, x_m = (x + ε(A·a + B·b))/(1 + ε). For small ε > 0 all members stay members at the same heights, and the ratio, the walls and (DIR) are kept.

*Proof.* The first two coordinates of x_m are (1, 1), and z_m(x_m) = 0. For another member n with the same old hub, z_n(x_m) = ε(A·z_n(a) + B·z_n(b))/(1 + ε) > 0, because z_n is ≥ 0 on a and b and not 0 on both, as no pair (a, b) occurs twice. For a member n with another old hub z_n(x) > 0, and ε is small. (DIR) is strict. ∎

So it is enough to treat nine members with nine different hubs. Three slots with all a's and b's in each and no pair twice form a Latin square of order 3; after renaming a's and b's, a + b = number of the slot (mod 3).

## 3. The sign conditions
19 vectors in ℝ⁵: 3 a, 3 b, 9 x and four helpers T₁ = (0, 0, 1, 0, −t₁), T₂ = (0, 0, 1, 0, −t₂), U₂ = (0, 0, 0, 1, 0), U₃ = (0, 0, 0, 0, 1). Unknown: the sign of each 5 × 5 determinant.

1. *Fixed signs:* det(a, b, T, U₂, U₃) = 1 − a₂b₁ > 0, det(a, x, T, U₂, U₃) = 1 − a₂ > 0, det(b, x, T, U₂, U₃) = b₁ − 1 < 0. (DIR) says exactly that det(a, b, x, T, U₃) has one sign for all triples; we take +. *Zeros:* determinants with more than two of T₁, T₂, U₃, or in which all vectors outside the helpers are x's; for straight walls also all a's, or all b's.
2. *Relations:* the three-term Grassmann-Plücker relations that touch at most two of the nine hubs. Leaving relations out only makes "impossible" harder to reach.
3. *Member (a, b, x) in slot j:* some function is 0 on a, b, x, positive on the other a, b, x and on U₃, and has the signs of the slot on T₁, T₂ (its value on T_i is height minus t_i). The functions that are 0 on a, b, x form a plane, so in the quotient by a, b, x this says that no three of the signed vectors surround the origin. This is written out for all triples; with so few relations a shorter form would be too weak.

A small movement inside the class makes all other determinants nonzero and keeps members and (DIR), since these conditions are strict. A member on a slot border can be moved into the slot, because by (DIR) the height is not constant along the line on which its functions live.

## 4. Results
| pattern | walls | variables / clauses | answer | proof file |
|---|---|---|---|---|
| 9 own hubs, 3 slots | straight | 6,105 / 4,458,503 | IMPOSSIBLE | accepted by drat-trim |
| 9 own hubs, 3 slots | bent on both sides | 6,123 / 4,580,983 | IMPOSSIBLE | accepted by drat-trim |
| 3 hubs, one for each slot | straight | 1,062 / 650,783 | IMPOSSIBLE | accepted by drat-trim |
| 3 hubs, one for each slot | bent on both sides | 1,080 / 683,791 | IMPOSSIBLE | accepted by drat-trim |

On 26 December 2026 all four proof files were checked once more, against encodings written again by `gen.cpp`: each time "VERIFIED". The full files (up to 48 MB) are not included. For the two lines with nine hubs `logs/` has the part that is needed (1,577 and 7,413 clauses) with its proof file, which drat-trim accepts as well.

**How checked.** Reader B563 derived the fixed signs, the zeros, the member rule and the general position again by hand, wrote a program of its own from section 1 (not from `gen.cpp`), and got IMPOSSIBLE for all four lines, for the lines with one hub for each slot with two solvers. Its encodings agree clause by clause with those of `gen.cpp`. It did not run drat-trim itself; a small proof checker of its own accepts all four proof files. Controls that must be possible are: two slots, and real examples with exact numbers. Without (DIR), or with any one member left out, the signs are no longer contradictory. If the fifth coordinates may have different signs, the case of nine hubs is undecided.

**What this does not say.** It forbids one small pattern. It gives no bound for the number of members of a family.

## 5. Files (`code/three-slots/`)
`gen.cpp` (writes the encoding: `./gen spec/O2_B out.cnf`), `mk.py` (writes the pattern files in `spec/`; O2 = nine hubs, A = one hub for each slot, S = straight, B = bent), `logs/` (results of drat-trim; `O2_S-core.cnf` with `O2_S-core.drat` and `O2_B-core.cnf` with `O2_B-core.drat`), `control.py`, `realcheck.py`, `exact5.py` and `real/` (tests with real examples; these programs need the folders of the working session), `*.out` (their outputs). B563's report and programs: [../reviews-addenda-50-55/B563/](../reviews-addenda-50-55/B563/REPORT.md).
