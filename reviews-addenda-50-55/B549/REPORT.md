# REPORT B549: sections 10.5, 10.6 and what belongs to them (DRAFT-54.md)

**Verdict: READY AFTER REPAIRS.** One serious finding (F1): with the word "near" as this text defines it, Theorems 54.26 and 54.28 are FALSE. The source has the right notion (rank boxes); a changed definition repairs it, and then all proof steps hold. One small gap in Corollary 54.29 (F2). The parts written anew (Lemmas 10.8, 10.9, Step 4, renumbering, tame D_x) are correct.
Read cold, by hand. No mathematics was computed; a script was used only to check that each old text occurs once. No web: the published theorems were not looked up by me.

## Serious
### F1. "M₀-near" is defined without ties; 54.26 and 54.28 are then false
The draft counts only numbers *strictly between* d and e·D_x. Equal numbers cost nothing. Neither theorem asks that the D_x differ (54.26 asks it only when the D_x are the tame group).
*Counterexample.* Let all D_x = 0. Then for any triple, any e and t = e·Q_b, no e·D_x′ lies strictly between d and e·D_x = 0, so every triple is 0-near in every direction.
- 54.28: Q_b = n points on G at distance ≥ 1/(Kn), s_a = 1, any P_a, triples (a, b, a + b mod n). These are n² triples, no two sharing two entries. The theorem says there is no such system.
- 54.26: Q_b a square lattice. Keep each pair (a, b) with probability 1/4, give it a random hub, delete one triple from each conflict. On average at least 3n²/16 triples stay. The expected number of complete 5 × 5 grids is at most n^(5+5+9−25) = n^(−6). So for large n there is a system with order n² triples, all 0-near, without a 5 × 5 grid.

*Where the proof breaks:* Step 0. "The M₀ + 1 next numbers reach at most to distance K/n, with at most C·M₀ exceptions" is false for tied numbers. It also breaks on the side of the b's: a lattice has about √n equal numbers e·Q_b in a lattice direction, and the next value is about n^(−1/2) away, not K/n. So asking for different D_x would not be enough.
*Source:* P985 and S1-proof use rank boxes ("within M₀ ranks"), where ties are broken, and 54.22 delivers exactly that. So the draft's hypothesis is weaker than the source's and its statement stronger. Corollary 54.29 is not affected once the definition is changed.
*After the change I derived Step 0 again:* gaps are counted along the order of the labels, so at most C·M₀·n/K + C·M₀ labels fail, ties included. The notion passes to subsets of labels, and it is the same notion after the exchange of Q and D.

Old 1:
```
A triple is **M₀-near for the direction e** if the line d = e·P_a + s_a·t in the (t, d)-plane has a point (t, d) such that at most M₀ of the numbers e·Q_b′ lie strictly between t and e·Q_b, and at most M₀ of the numbers e·D_x′ strictly between d and e·D_x.
```
New 1:
```
For each direction e we put the labels b in an order by the numbers e·Q_b, and the labels x in an order by the numbers e·D_x; ties are broken in some way, the same for all triples. A triple is **M₀-near for the direction e** if the line d = e·P_a + s_a·t in the (t, d)-plane has a point (t, d) with the following property. If t > e·Q_b, at most M₀ of the labels b′ after b have e·Q_b′ < t; if t < e·Q_b, at most M₀ of the labels b′ before b have e·Q_b′ > t; and the same for d and the labels x. (Labels with equal numbers count here. If one counted only the numbers strictly between, Theorems 54.26 and 54.28 would be false: with all D_x equal every triple would be near.)
```
Old 2:
```
For all but C·M₀·n/K of these b the M₀ + 1 next numbers e·Q_b′ on each side of e·Q_b reach at most to distance K/n, unless there are fewer than M₀ + 1 left on that side (at most C·M₀ exceptions).
```
New 2:
```
For all but C·M₀·n/K of these b the M₀ + 1 next labels in the order, on each side of b, have numbers at distance at most K/n from e·Q_b, unless there are fewer than M₀ + 1 labels left on that side (at most C·M₀ exceptions). For the other b we have |t − e·Q_b| ≤ K/n.
```
Old 3:
```
By Theorem 54.22 all but C·n²/M₀^(1/2) members are M₀-near for each of them;
```
New 3:
```
By Theorem 54.22 all but C·n²/M₀^(1/2) members are M₀-near for each of them (with the order of the labels that the small move there gives: a point of the closed box of M₀ × M₀ ranks has fewer than M₀ labels between it and b, or x);
```

### F2. Corollary 54.29 uses 7.3, which needs independent vectors; members with dependent vectors are not taken out
In 7.3 "the three vectors are independent" is used twice, and Theorem 54.22 counts dependent members among the near ones. The gap closes in one line. If a, b, x are dependent, the first two coordinates give x = a + s_a·b. If l shows any member of x, then 0 = l(x) = l(a) + s_a·l(b) with l ≥ 0 on both, so that member is {a, b, x}. So each hub has at most one, at most n in all.

Old:
```
Half of the c·n² members have their point in one chart. Take six directions
```
New:
```
If the three vectors of a member are dependent, then x = a + s_a·b. A linear function that shows a member of this hub x is 0 on x, so also on a and on b; so x has only this one member. We leave these members out, at most n. At least a third of the c·n² members are left with their point in one chart, for large n. Take six directions
```
and Old:
```
choose M₀ so that this is at most c·n²/4.
```
New:
```
choose M₀ so that this is at most c·n²/6.
```

## Smaller
### F3. Table 10.6: "nothing proved" and "few values" are not exact
(a) 54.21 (b) also needs few ratios (K·K′ small against n), and (DIR) in each class. (b) "OPEN, nothing proved" ignores this text's own Theorems 54.4 to 54.6 and 54.12, which hold without an uphill direction when one group is flat.

Old:
```
**OPEN**; settled only if b₁ takes few values (54.21 (b))
```
New:
```
**OPEN**; settled only if b₁ takes K values and the ratio c₂/c₁ takes K′ values with K·K′ small against n (54.21 (b))
```
Old:
```
**(2C) is open.** With c₁, c₂ > 0:
```
New:
```
**(2C) is open.** The table is for c₁, c₂ > 0 and for three groups without a further condition on their position. Cases with one flat group are settled in part without an uphill direction and are not repeated in it: Theorem 54.4 (one side bent, few ratios, the q_b in one plane), 54.5, 54.6 and 54.12.
```

### F4. Who read what
I am B549. I read sections 10.5 and 10.6, including Lemma 10.9. I found no report of a B548 in the folder, only the draft and the sources, so I cannot say what B548 has read. The header sentence "section 10 by another one (B548)" should be set right by the session in the same way.

Old:
```
its proof here was written with this text and read by B548 only
```
New:
```
its proof here was written with this text and read by B549 only, who also found that the word "near" had to be defined with ties
```

### F5. 54.28: "closed curve with positive curvature" may wind twice (a limaçon with a loop)
Lemma 10.9 needs a strictly convex curve.

Old:
```
Let G be a closed C² curve with positive curvature and c, K, M₀ > 0.
```
New:
```
Let G be a simple closed C² curve with positive curvature (so G is strictly convex) and c, K, M₀ > 0.
```

### F6. The letter K has two meanings in the proof of 54.28
Old:
```
Step 0 needs only that the Q_b are bounded. It gives
```
New:
```
Step 0 needs only that the Q_b are bounded. (Its constant K is not the K of this theorem; below, K is the one of the theorem.) It gives
```

### F7. Order of the constants: L depends on M too
Old:
```
The order of choice is: c, M₀, w; then K; then L; then T; then n.
```
New:
```
The order of choice is: c, M₀, w, M; then K; then L; then T; then n. The constants c, c′, c₁, …, c₅ and C do not depend on L or T, except where c(L) is written.
```

### F8. Step 4 does not say which hypothesis of Tao's theorem is met
Old:
```
each has covering number between cn and n at the scale 1/n. The theorem gives
```
New:
```
each has covering number between cn and n at the scale 1/n. At least c·n² of the products φ_a′^(−1)φ_a lie in C·n balls of radius 1/n, so by Cauchy's inequality at least c·n³ pairs of products agree up to C/n: the energy at this scale is as large as it can be, up to a constant. This is the hypothesis. The theorem gives
```

### F9. Section 16 does not name the limit of 54.29
Old:
```
- Not that Theorems 54.24 and 54.26 can be joined.
```
New:
```
- Not the case of one bent side and one ratio without an uphill direction in full: Theorem 54.29 needs slopes that are spread out in the plane. Slopes near curves or in tight clusters stay open.
- Not that Theorems 54.24 and 54.26 can be joined.
```

### F10. Summary, point 7: "almost every member lies close to a line" is proved in two of the positions only
Old:
```
*With no uphill direction*: almost every member lies close to a line that belongs to it, in every direction.
```
New:
```
*With no uphill direction*: almost every member lies close to a line that belongs to it, for each direction, if only the ridges of one roof bend or if only the ratios are free (not both).
```

### F11. Section 11 ("All results in one table") has a row for 54.29, but none for 54.26 to 54.28
Old:
```
| one side bent, one ratio, no uphill condition, slopes of the b's or of the hubs spread out in the plane (54.29) | o(n²), no rate | TWO READERS, rests on Addendum 53 and published theorems |
```
New:
```
| one side bent, one ratio, no uphill condition, slopes of the b's or of the hubs spread out in the plane (54.29) | o(n²), no rate | TWO READERS, rests on Addendum 53 and published theorems |
| systems of triples near their lines, no uphill condition (54.26 to 54.28) | order n² forces a complete M × M grid (54.26 for spread-out slopes, 54.27 for exact incidences); order n² is impossible for separated points on a convex curve (54.28) | TWO READERS; 54.26 and 54.27 rest on published theorems, 54.28 on none |
```

## Derived again by hand, correct
- **Step 0** with the repaired definition: share 2/5, 15 pairs, 2/75; loss counts for b and x; (10.2).
- **Step 1:** T·w(T/n)·n close pairs; spacing T/(4n) for T ≥ 8CK; at most 1/c″ maps in a ball. c₁, c′, c″ do not depend on T.
- **Lemma 10.7:** constant C₂, three ranges of k, diagonal and off-diagonal sums, measure cW² of lines.
- **Step 3:** order η, C₁ = CK/η, r; at most r·n³ quadruples.
- **Step 4:** the map into SL₃(R) is a homomorphism with determinant 1; H₀y is the right side, since φ_a′^(−1)φ_a then lies in y^(−1)H₀²y; |H^m| ≤ C_m·n^(−2); |H| ≥ c·n^(−2); orbits.
- **Lemma 10.8:** the choice of t stops after boundedly many steps; (1 − x)/(1 + x) ≥ 1 − 2x gives 1/(4L); L steps move at most a quarter; S^L in H⁴; ∫|V ∩ gV| dg = |V||V^(−1)|; |S| ≥ (c₀/2)t²|H|. Only left invariance and c₀ are used.
- **Steps 5 and 6:** powers of u are at least c·T/n apart. c₄ and c₅ do not depend on L: only H⁴, H⁵ and H⁶ enter. L before T is consistent, because Step 1 asks only for T large and n large after T. All a(i), b(j), h(m) are different, and the indices stay below 3M.
- **Tame D_x:** ratios 1/s_a, the same line, the renumbering (indices up to 2M − 1 < 3M).
- **54.27:** sign of s_a, Szemerédi-Trotter count, no torsion, exact form of Step 6.
- **Lemma 10.9:** all cases: shift with two points on one parallel, middle point; ratio below 1 by the inverse; centre inside, on the border, at a point; two points on one ray; middle ray.
- **54.28** (with F1, F5): limit, normal parts and common zeros, final count.
- **54.22:** the sum over boxes. **7.3** for bent walls: the argument uses only strict faces of independent vectors.

## Compared with the sources
- With F1 repaired, hypotheses and conclusions of 54.26 to 54.29 are those of P985, not stronger. 54.27 has the readers' conditions (s_a ≠ 0, Q_b different, D_x different).
- Each of the four statements says "no uphill condition".
- Section 13 says clearly that T, FK, ST and SA were quoted from memory when the proofs were written and read, and were compared with the papers afterwards. ST, SA and FK are used in the form given there. For T see F8.
- Section 17: "the readers computed nothing" agrees with B506 and B507.

## Not done
- The papers of Tao, Sanders, Szemerédi-Trotter and Furstenberg-Katznelson were not opened, so the exact wording of Tao's Theorem 6.10 (with the two cosets) rests on section 13.
- Sections 10.2 to 10.4 were only read through, except 54.22. Section 7 was read quickly, 7.3 with care. Sections 2, 5, 6, 8 and 9 were not read.
- The grid theorem was taken as quoted. That Addendum 50 is equivalent to (2C) was not checked.
