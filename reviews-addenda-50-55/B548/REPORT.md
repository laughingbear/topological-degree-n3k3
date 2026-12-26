# REPORT B548

Reader B548 (Claude), 2026-12-25. One reading, by hand. **I computed nothing** (a small script only checked that every old text below occurs exactly once in the draft).

## Verdict: READY AFTER REPAIRS

No theorem falls and no exponent changes. Two statements (54.22, 54.24) are false for extreme sizes as worded and need a side condition (M ≤ n; n ≥ K). One definition in 10.1 is a wrong formula. One step of the proof of 54.25 quotes a weaker statement than it uses. The hypothesis of 54.21 (b) must be written out. Findings 1 to 7 are the serious ones, 8 to 14 are small.

## Findings

### 1. SERIOUS (false sentence). 10.1: the cell of a is defined by a wrong formula
f and f − p + a₂g agree exactly where p = a₂g, which is not the cell of a. The cell of a is where a gives the minimum f, that is f = p − a₂g. (Later proofs use the right definition: in Lemma 10.1, 'cell of a' gives F_y = L_(a,q′,y).)

Old:
```
The set where f and f − p + a₂g agree, the cell of a, need not be convex
```
New:
```
The set where f = p − a₂·g, the cell of a, need not be convex
```

### 2. SERIOUS (false as stated). Theorem 54.22 needs M ≤ n
Counterexample for 'every M ≥ 1': n = 1, one a, b, x with a_p + s_a·b_q ≠ d_x. It is a member, the only box is the single point (b_q, d_x), and the line misses it. So there is 1 exception, but C/M^(1/2) < 1 for M > C². The proof sums over m from M up to n, so it gives the claim for M ≤ n only; M must also be a power of 2, since boxes are defined only then. The use in 54.29 (M₀ fixed, n large) is not affected if M₀ is taken as a power of 2. Neither reader nor source says M ≤ n.

Old:
```
For every M ≥ 1 all but C·n²/M^(1/2) members (a, b, x)
```
New:
```
For every power of two M ≤ n all but C·n²/M^(1/2) members (a, b, x)
```

### 3. SERIOUS (false as stated). Theorem 54.24 needs n ≥ K
Same example: n = 1, one member with a_p + t_x·b_q ≠ d_x is an exception, but ε·n² = ε < 1. The proof takes N ≥ K up to n, so it needs n ≥ K.

Old:
```
there is K, which depends on ε only, such that for all but ε·n² members of a family the line
```
New:
```
there is K, which depends on ε only, such that for n ≥ K and for all but ε·n² members of a family the line
```

### 4. SERIOUS (a step of the proof of 54.25 does not follow as written). Step (iii) uses more than step (i) says
(i) speaks of three members with ONE hub. In (iii) 'rank z ≤ max(rank z″, rank z′)' is used with z″, z′ on the hub y but z on any hub. Lemma 10.6 does give this (its last sentence speaks of any member between), and the source page P984 (a) states it so: 'between two members of S with the same hub no member of S has a q higher than both'. The draft lost it. The theorem stands.

Old:
```
(i) By Lemma 10.6, for three members of S with one hub, the middle one is not higher than both others. So along each hub
```
New:
```
(i) By Lemma 10.6, if two members of S have a common hub, no member of S at a height between them, whatever its hub, is higher than both. (The b's of S are interior in J, so the members outside J that the lemma asks for exist.) So along each hub
```

### 5. SERIOUS (hypothesis unclear). Theorem 54.21 (b): which vectors must satisfy (DIR)
The head 'Let (DIR) hold' stands over (a) and (b), but in (b) b₁ ≠ 0 is allowed, where (DIR) of 10.1 is not defined; and the true hypothesis is only 'for the new vectors written in the proof'. What the proof needs (derived again; same as B500 (6), B501 (6)): for each value β of b₁ one direction for all a, all x and all b with b₁ = β, for the eliminated forms. The condition s > 0 reads c₂ > a₂c₁ for every β, because t′ − a₂′ = (c₂ − a₂c₁)/((c₁ − c₂β)(1 − a₂β)). The introduction to section 10 has the same fault: (b) does not need one common direction, and the remark on negative ratios needs one but is not in the list.

Old:
```
*Let (DIR) hold, with a₂ arbitrary.*
- *(a) If Γ has N arcs
```
New:
```
*Let a₂ be arbitrary.*
- *(a) Let (DIR) hold. If Γ has N arcs
```

Old:
```
Suppose that in each of the K classes the condition s > 0 and the uphill condition (DIR) hold for the new vectors written in the proof; the direction e may change from class to class. Then
```
New:
```
Suppose that c₂ > a₂c₁ for all a, x, and that for each value β of b₁ there is a direction e = e(β) with e·grad(p/(1 − a₂β) + s·q − w/(c₁ − c₂β)) > 0 for all a, all x and all b with b₁ = β, where s = c₂/(c₁ − c₂β) − a₂/(1 − a₂β), which is > 0. (This is (DIR) for the new vectors in the proof, one class at a time.) Then
```

Old:
```
Four results (54.21, 54.23, 54.25 and the corollary 54.21 (b)) need it. The others do without it, but then they say less.
```
New:
```
Theorems 54.21 (a), 54.23, 54.25 and the remark on ratios of negative sign need one direction for all triples; 54.21 (b) needs one for each value of b₁. Theorems 54.22, 54.24 and 54.26 to 54.29 do without it, but then they say less.
```

### 6. SERIOUS (claim too wide). Table in 10.6, row 'both sides bent'
54.21 (b) gives C·(KK′)^(1/2)·n^(3/2). With few values of b₁ but free ratios (K′ of order n) this is order n², so nothing is settled by it.

Old:
```
**OPEN**; settled only if b₁ takes few values (54.21 (b))
```
New:
```
**OPEN**; settled only if b₁ takes K values and the ratio K′ values with K·K′ = o(n), with an uphill direction for each value of b₁ (54.21 (b))
```

### 7. SERIOUS (claim too wide). Plain-language summary, point 7
The statement about lines is proved for one bent side with one ratio (54.22) and for straight walls with free ratios (54.24). For both together 10.6 itself says 'nothing proved'. Also, the exceptional members depend on the direction.

Old:
```
*With no uphill direction*: almost every member lies close to a line that belongs to it, in every direction. With one ratio and one bent side a family
```
New:
```
*With no uphill direction*: if only the ridges of one roof bend, or if only the ratios are free, then for each fixed direction almost every member lies close to a line that belongs to it. For both together nothing is proved. With one ratio and one bent side a family
```

### 8. Repair of B504 (R1), B505 (ii) and B503 not worked in: general position is not written out; and it does not speak of 54.22, 54.24
What stands there is right under (DIR). Missing: (1) all e·grad q different ('rank' in the proof of 54.25 needs it; walls not parallel to e gives it only for neighbouring cells); (2) for Fact 2, that k_ax, k_a′x′ differ as functions and that no q agrees with both on a whole line, else the concave function may vanish on an interval; (3) that (DIR) survives. Such a move exists: three functions of the kind q, (w_x − p)/s_ax never have a forced linear relation. For 54.22 and 54.24 the paragraph does not apply (it begins 'Under (DIR)'); there the proofs take out dependent members first, which is right, but the reader should be told.

Old:
```
So members survive small moves of all p, q, w (with a₂ and t_x kept). We choose one point
```
New:
```
So members survive small moves of all p, q, w (with a₂ and t_x kept), and so does (DIR), which is finitely many strict inequalities. So we may assume, besides 1.2, that all numbers e·grad q are different, that no two of the functions k_ax = (w_x − p)/s_ax are equal, and that no q agrees with two of them on a whole line. Theorems 54.22 and 54.24 do not assume (DIR); there members with dependent vectors are treated first, and (DIR) is used only inside boxes, with e or −e. We choose one point
```

### 9. Proofs of 54.22, 54.24: why an exception stays an exception after the small move; what the closed box is
One sentence is missing (B500 (7) asked for it): the line misses a CLOSED box, an open condition, so the member is still an exception after a small move.

Old:
```
are cut in order into blocks of m. Ties are broken by a small move.)
```
New:
```
are cut in order into blocks of m; the closed box of two blocks is the smallest rectangle that contains all their points. Ties are broken by a small move.)
```

Old:
```
have d_x = a_p + s_a·b_q, so they have the property. The others survive a small move. Let n and M be powers of 2.
```
New:
```
have d_x = a_p + s_a·b_q, so they have the property. The others survive a small move, and an exceptional member stays exceptional, because its line misses a closed box. We may take n as a power of 2 (else take the next one; some blocks are then not full).
```

Old:
```
have a_p + t_x·b_q = d_x, so they have the property. Let n and K be powers of 2, boxes as in 54.22.
```
New:
```
have a_p + t_x·b_q = d_x, so they have the property. The others are moved slightly as in 54.22. Let n and K be powers of 2, boxes as in 54.22.
```

### 10. Proof of 54.23: the constants use m = c·n²/R exactly, but members were left out
After leaving out up to 2n + M^10 members m is a little smaller than c·n²/R, and the inequalities in (c), (d) are written for equality (in (d) without any slack). With m ≥ c·n²/(2R) I get: non-spanning 0.48m ≤ m/2; low pairs at least 43·n²/ε > 9n²; m > n from M^10 < cn/2; and in (d) 16 in place of 8. The order of M and the exponent 1/61 do not change.

Old:
```
that Γ visits, at most 2n. For a member z
```
New:
```
that Γ visits, at most 2n. With the fewer than M^10 < cn/2 members left out in (d), at least c·n²/2 members remain if c ≥ 5/n and n ≥ 5; otherwise there is nothing to show. For a member z
```

Old:
```
with equally many members, m each, where m > n.
```
New:
```
with equally many members, m each, where m ≥ c·n²/(2R) and m > n.
```

Old:
```
m²/(256W_r²) ≥ c²n²/(256c₁²R) low pairs
```
New:
```
m²/(256W_r²) ≥ c²n²/(1024c₁²R) low pairs
```

Old:
```
Let M be a whole number with √M ≥ 8C₁²/(cε²)
```
New:
```
Let M be a whole number with √M ≥ 16C₁²/(cε²)
```

### 11. 10.2, ratios of negative sign, and 10.6 item 5: the case c₁ < 0 < c₂ is missing (repair asked for by B500 (8), B501 (8))
With x = (1, t_x, w) the paragraph covers c₁ > 0 > c₂ only. Item 5 of 10.6 ('hubs with negative first entries … see the end of 10.2') points to it for exactly the case that is not there. Derived again: exchange the first two coordinates, then Q plays the hubs.

Old:
```
So under (DIR) the bound is C·n^(3/2). (Read by B500 and B501.)
```
New:
```
So under (DIR), meant as e·grad(p + t_x·q − w_x) > 0 with these t_x < 0, the bound is C·n^(3/2). Here the hubs (c₁, c₂, w) have c₁ > 0 > c₂. If c₁ < 0 < c₂, exchange the first two coordinates; then P and Q change places, x is scaled to c₂ = 1, and Q becomes the hub group. (Read by B500 and B501.)
```

### 12. 10.3: 'order n² arcs' is not shown at the place quoted
The end of section 5 gives three examples (25, 113, 265 arcs for 4, 8, 12 hubs), no statement for all n. The same holds for 'is not bounded by a multiple of |X|' in section 5 itself: true if the examples belong to a family for all n, which is not written there and which I could not check.

Old:
```
The number of arcs can have order n² here (end of section 5), so arcs must not be counted.
```
New:
```
The number of arcs can be far larger than the number of hubs here (examples at the end of section 5: 25, 113 and 265 arcs with 4, 8 and 12 hubs), so arcs are not counted.
```

### 13. Section 11, row 54.21: the second half is not 'one side bent' and not 'one direction for all'
The bound with K and K′ belongs to 54.21 (b), where both sides may bend, with a direction for each class.

Old:
```
at most C·n^(3/2); with K values of b₁ and K′ ratios C·(KK′)^(1/2)·n^(3/2)
```
New:
```
at most C·n^(3/2). Both sides bent, K values of b₁, K′ ratios, one direction uphill for each value of b₁: at most C·(KK′)^(1/2)·n^(3/2)
```

### 14. Statements about reader B548 (me) that are not true
I read 10.1 to 10.4 (and 1.2, 1.3 and parts of 5). I did not read 10.5, so not Lemma 10.9 or its proof. If somebody else read 10.5, put that name in.

Old:
```
(B545, B547), section 10 by another one (B548).
```
New:
```
(B545, B547), sections 10.1 to 10.4 by another one (B548), who did not read section 10.5.
```

Old:
```
its proof here was written with this text and read by B548 only
```
New:
```
its proof here was written with this text; B548 did not read it
```

## Answers to the questions
1. *Uphill direction, hypotheses, constants.* 54.7, 54.8, 54.21 (a), 54.23, 54.25 state (DIR) for all triples; 54.22 and 54.24 say that none is assumed. Constants and exponents agree with P982, P983, P984: N + 10(|P||Q|N)^(1/2), 2|X| − 1, (KK′)^(1/2)·n^(3/2), 1/61, 1/60, n^(7/4). Stronger than what is proved: 54.22 (every M ≥ 1; the sources do not limit M either) and 54.24 (all n). 54.21 (b): see finding 5.
2. *Proofs.* All signs are right. Repairs of B500 to B505 that are in: c₁ > 0, turning e, dependent members, closed box, 6n²/N² batches, M whole, W, V ≤ 3n for R = 1, no condition W_r ≤ V_r, empty P_k and Q_k, factor 2 for charts, (DIR) per class. Not or not fully in: findings 8, 9, 10, 11.
3. *Negative ratios:* right for c₁ > 0 > c₂ (the sign change to −e is right), the case c₁ < 0 < c₂ is missing. *General position:* right under (DIR), incomplete, and it does not speak of 54.22 and 54.24; their proofs handle it correctly.
4. *Summary, tables.* Point 6 is true. Point 7 is too wide. Rows 54.22 to 54.25 in section 11 are true; row 54.21 mixes (a) and (b). In section 17 all numbers for 54.21 to 54.25 agree with the reports: 1,767 = 988 + 779; 1,575 and 52,539; 2,422; 224; 4,304 and 2,291,376; 951, 10,895 and 1,406,910; at most 3 runs, also in the controls; at most 2 crossings.

## What I did
- *Derived again by hand, every step:* Lemmas 5.1, 5.2, 5.3, Theorems 54.7, 54.8; formula (10.1); Lemma 10.1; 54.21 (a) and (b); the paragraph on negative ratios; 54.22; Lemma 10.2; 54.23 (a) to (d) with all constants; 54.24; Facts 1 and 2; Lemmas 10.3 to 10.6; 54.25 with both cases, (i) to (iii) and the sizes.
- *Only read and compared:* sections 1.2, 1.3, the summary, 10.6, sections 11, 16, 17; P982, P983, P984, TheoremJ-proof.md, B500 to B505. Remark 5.4: only its count (144, 24).
- *Not done:* 10.5 (54.26 to 54.29, Lemmas 10.7 to 10.9), the exact examples at the end of section 5, 54.9 and all other sections; the numerical tests of the earlier readers were not run again. The changed sentences above have been read by nobody but me.
