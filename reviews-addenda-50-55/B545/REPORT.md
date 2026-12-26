# REPORT B545, draft (e), Addendum 54
2026-12-25, 23:13 to 23:21 PT. Reader: Claude. No human has checked this.

**VERDICT: READY AFTER REPAIRS.** No theorem is wrong and no statement is stronger than its page. No serious error. Five medium findings (two missing steps with easy repairs, one incomplete statement, one gap in the literature section in two places) and nine small ones. Every old text below occurs exactly once in README.md.

## Findings

### 1. [MEDIUM] 54.11, removal of dependent members: reason missing for families where only pairs or triples fit
The theorem is also claimed for such families and section 8 uses it there, but section 1.2 gives the reason (one member per hub) only for members under common roofs. The claim is true: apply the same reason to two triples alone. This also justifies the extra n in "+ 2n".

OLD:
```
**Proof.** Take out the members with p + t_x·q constant: at most one for each hub, so at most n. Then move all gradients a little,
```
NEW:
```
**Proof.** Take out the members with p + t_x·q constant: at most one for each hub, so at most n. (Two triples (p, q, x), (p₁, q₁, x) that fit are members under the roofs f, g made of these four functions only. If p + t_x·q is the constant h_x, then F_x = (f − p) + t_x(g − q) is 0 only where p and q are lowest, so (p₁, q₁, x) has no point. This uses that two triples fit, nothing more.) Then move all gradients a little,
```

### 2. [MEDIUM] Section 9: "by the grid theorem the second case holds" skips the dependent members
The way from R⁵ to R⁴ in 7.3 needs independent vectors, and a full track may contain a member with p + t_x·q constant (at most one per hub); nothing is said about it here. Theorem 54.12 gives the statement directly, with a rate and without the grid theorem. (The indices of the c_i also do not fit "0 ≤ k < K".)

OLD:
```
An m × m track is a complete grid in the sense of Addendum 53 (take b_j = hub j and c_i = p_(M+1−i)), so by the grid theorem the second case holds, for any signs. In signs (+) Theorem 54.10 says more:
```
NEW:
```
The second one, for any signs: a part of an m × m track that consists of members is a family with |P| = |X| = m and |Q| = 2m − 1, so by Theorem 54.12 it has at most C·m^(3/2)·log m elements (m ≥ 2). (A full track is also a complete grid in the sense of Addendum 53, with p's and hubs counted from 1, b_j = hub j and c_i = p_(M+1−i).) In signs (+) Theorem 54.10 gives a constant:
```

### 3. [MEDIUM] 54.14: the statement does not name the published theorems
The statement only says "on published theorems"; the names stand far away in section 12.

OLD:
```
rests on the grid theorem of Addendum 53, which is computer-assisted and checked in Lean, and on published theorems).**
```
NEW:
```
rests on the grid theorem of Addendum 53, which is computer-assisted and checked in Lean, and on published theorems of Davenport and Schinzel, of Plünnecke and Ruzsa, of Freiman and Ruzsa, and of Furstenberg and Katznelson; the grid theorem itself uses the theorem of Hales and Jewett).**
```

### 4. [MEDIUM] Literature: 54.7, 54.13 and 54.15 are not listed as unsearched, 54.8 is called searched
Page P833 says "Literature on Theorems 6 and 9 not searched" (here 54.7 and 54.15; 54.8 is its Corollary 7). LIT.md has a search only for the bound on the model problem.

OLD:
```
- *Model problem (54.14), one direction uphill (54.8):* we found no earlier source;
```
NEW:
```
- *Model problem (54.14):* we found no earlier source;
```

### 5. [MEDIUM] Same point, second place
See the finding before.

OLD:
```
one flat group in general (54.6), sign reduction (54.11), few ratios (54.20), tracks (54.18, 54.19):*
```
NEW:
```
one flat group in general (54.6), one direction uphill (54.7, 54.8), sign reduction (54.11), flat B inside the plane problem (54.13), members that are nearly sums (54.15), few ratios (54.20), tracks (54.18, 54.19):*
```

### 6. [SMALL] Status line is out of date
P1000 and P1001 exist and their repairs are in the draft. (Whether to call the draft final is the window's decision.)

OLD:
```
It waits for the verdicts of the review of 2026-12-25 (page P1000).
```
NEW:
```
The review of 2026-12-25 is finished, and its repairs are worked in (section 16).
```

### 7. [SMALL] Section 12: how the sources were compared
P1001: the texts were read through machine summaries, not page by page. The table says this only for Fox and Sudakov.

OLD:
```
## 12. What is quoted
```
NEW:
```
## 12. What is quoted
The comparison with the printed statements was made through machine summaries of the texts named in the last column, not page by page.
```

### 8. [SMALL] 54.18: tag
B351 found the proof. I (B545) derived it again from the statement: correct, for any signs. So it now has one reader who did not find it.

OLD:
```
**Theorem 54.18 (law for tracks; ONE READER, who found the proof).**
```
NEW:
```
**Theorem 54.18 (law for tracks; ONE READER besides the finder).**
```

### 9. [SMALL] 54.18: tag in section 16
As above.

OLD:
```
| 54.18 | B351, who found the proof | |
```
NEW:
```
| 54.18 | B351, who found the proof; B545, who derived it again | none needed |
```

### 10. [SMALL] 54.18: "partial track" is not defined; signs (+)
The page states the law inside signs (+) and says that it holds without them. One sentence covers both.

OLD:
```
**Proof.** Deleting unused functions and hubs keeps members. Suppose for some δ > 0 and arbitrarily large m there is a partial m × m track with a set S of at least δm² places (k, x).
```
NEW:
```
The same holds inside signs (+).

**Proof.** Deleting unused functions and hubs keeps members and signs. Suppose for some δ > 0 and arbitrarily large m there are m functions p, 2m − 1 functions q and m hubs for which the triple (p_k, q_(k+x), x) is a member at all places (k, x) of a set S of at least δm² places.
```

### 11. [SMALL] Definition of a circle in 7.3 is vague
"the two triangles": which two? Addendum 53, Definition 1 is exact. Lemma 7.1 is correct for that definition.

OLD:
```
with x₁ − z₂ = x₂ − z₃ = x₃ − z₁ in which some corner that is not common to the two triangles is used.
```
NEW:
```
with x₁ − z₂ = x₂ − z₃ = x₃ − z₁ in which at least one of these differences x_i − z_j uses, with positive weight, a corner that T_i and T_j do not share.
```

### 12. [SMALL] Lemma 7.1: say what a corner is, and which inequality is strict
The proof is correct. It uses that the three corners of a triangle are independent and that different corners are different rays (checked in 7.3), and it says "one inequality is strict" without the reason.

OLD:
```
So all are equal, but one inequality is strict. Contradiction. ∎
```
NEW:
```
So all are equal. But if x_i or z_j uses a corner that T_i and T_j do not share, then y_i(x_i) > y_j(x_i) or y_j(z_j) > y_i(z_j), and the inequality for this pair is strict. Contradiction. (Used: the three corners of a triangle are independent, so the weights are determined, and different corners are different rays.) ∎
```

### 13. [SMALL] 8.1: why the times at one p are different
Two hubs could have the same number t_x. (T) excludes it, but the text does not say so.

OLD:
```
For fixed p the times are all different, and for fixed q too.
```
NEW:
```
Different hubs that occur have different times: for t₁ = t₂ the strict inequalities (T) would say t₁x < τ < t₁x. So for fixed p the times are all different, and for fixed q too.
```

### 14. [SMALL] Section 16: "did not write what he read" is not true for every row
B247 (54.5) and B351 (54.18) found what they read; the table itself says so.

OLD:
```
Each read alone and did not write what he read.
```
NEW:
```
Each read alone and, except where the table says that a reader found the proof, did not write what he read.
```

### Not a text change
- The grid theorem is tagged "TWO READERS on paper" here and "THREE READERS" in the draft of Addendum 53. Use one count.
- NOTES section 3 (Freiman, Plünnecke, Keisler, Klazar, links) is still open. I looked up no reference.

## The points asked for
- **Lemma 7.1:** derived again, correct. Crossing: y_T(z) = y_U(z) forces z to use common corners only, in both triangles. Circle: the three inequalities close, one is strict. The use in 7.3 (heights from l_m, independent images, different rays, index map) is also correct.
- **54.11, "+ 2n":** correct. One n is the members with p + t_x·q constant, the other is the +1 in (2n/R + 1)n. P924 has "+ n" because it says that the rays of a member are always independent; that is false for these members, so "+ 2n" is the right form. (4R classes would do in place of (2R)².) Finding 1 supplies the missing reason.
- **54.18:** derived again, correct, any signs, no order of the t_x needed.
- **54.10 and Lean:** the draft's section 11 agrees with Statement.lean and with the report of reader B367 (signs (+), general position not assumed, empty sets allowed, 10 runs not a separate statement, "at most 5 hubs" proved). I did not run Lean. I could not open page P856 itself; the coordinator's summary of it agrees.
- **54.14:** rests on the grid theorem, and says so; names of the published theorems missing in the statement (finding 3), complete in section 12.
- **All shapes:** nothing is claimed (summary, sections 1 and 15).
- **Repairs of P1001:** those that concern this draft are in it: two charts in 54.8, no piece of the curve along a wall, n ≥ 2, stretching B, progression need not be proper, different rays, density form of step 6a with its source, later stop in 54.20 (b), "or share an edge" in the grid statement. The others concern Lemma B and section 4 of P834, which the draft does not use.

## Derived again by hand
54.1 (whole), 54.2, Lemmas 5.1 to 5.3, 54.7, 54.8, 6.1, 54.10, 54.11, 54.12, 54.13, 54.16 steps 2 to 6a, Lemma 7.1, proof of 54.14, 54.18, 54.20, all of 8.1 to 8.4 (Order, Facts 0 to 2, Lemmas N, M, V, W, V′, W′, the table and that its rows are all orders), the hits in 8.5, step 4 of 54.19.

## Own programs (folder w)
- 54.2 with fractions, a = 1 to 4: 1, 8, 27, 64 members, none fails.
- Lemmas V, W, V′, W′ by linear programs (floating point): 804, 1,114, 846, 997 random cases in which the pair conditions used in the proof hold; the three triples never fit. Control without conditions: 367 of 6,183 fit.
- 54.11: 2,879 random pairs of directions, the class always has signs (+).

## Only read
54.3 to 54.6, 54.9, 54.15, steps 6b and 6c, Lemma D and the sampling in 8.5, steps 1 to 3 of 54.19, credit and literature (against LIT.md).

## Not done
The computer step of 54.19; the published theorems themselves; the EXACT examples of section 5; the counts of tests in section 16 beyond those on P831, P832, P833, P1001, P723, P726, P944.
