# REPORT of cold reader B461 on P942 (sections 2, 4, 5, 6), 2026-12-25

**Gap or error found: YES** (none in the proofs of section 4; three in section 6, all in what is claimed to follow)

1. **Section 6, the "If": the bound asked for is not enough as printed.** "C·n^(3/2), or anything below n^2 by a fixed power" for a rising steep chain, read as a bound in n alone, gives nothing after the splitting: 2 n^(1/2) pieces times C n^(3/2) is 2C n^2. The missing theorem must gain in the size of the chain alone (three sizes), for example C(|A||B||C|)^(1/2) + C(|A|+|B|+|C|), or C(|A|+|B|)|C|^(1-δ). With that the count n^(7/4) (in general n^(2-δ/2)) is right.
2. **Section 6, item 2: "the same holds for all sign patterns" loses the exponent.** Theorem R as carried over on P924 section 2 turns n^(7/4) in signs (+) into n^(23/12), not n^(7/4). (For faces of a convex shape P830 gives n^(9/5); that step is not written for families without a circle.) "Far fewer than n^2" survives, the number does not.
3. **Section 6, item 3: "this position" is narrower than the words say, and one link is unreviewed.** The position of P924 Part B is exactly the plane problem (PP): hub rays strictly between the two points where the hub line meets the planes of B and of C, B-rays and C-rays each in a plane and each on one fixed side. The sentence "n^2 triangles with one group on a line always contain a circle of three" drops the condition on B and C. "(LQ-B) answered no" follows (P829, P830). "Only B is flat closed" follows only through P825 3.4, which is marked UNREVIEWED there; the texts of M3 / O-B, of (LQ-B) (P828) and of (RPS) (P921) are not in my files.
4. **Remark (3) is true, but only with the end point counted:** t_b = T_j(a,b) itself is forbidden, and for θ <= 0 the passing time must be read as +infinity. Proof below (it was missing).
5. **Theorem E: "gamma grows with c" must be strict (every pair rising), and it is needed.** On a falling chain that is "good" the bound is false (8, 13, 18 crossing-free members against 6, 9, 10).
6. Wording: "Pak's points and the P822 spheres could then never be made convex" says too much (meant: never with order n^2 of these triangles as faces; for those two point sets that is known already).

| item | verdict | remark |
|---|---|---|
| A. Section 2: picture (tau, s, z), B-lines, C-lines, "descending iff s > 0", X_ab, T_j, good = Lemma P+ condition, three kinds of chain | CORRECT | derived again from the rays; 895 random pairs, direct definition against the picture: 0 disagreements; x = 0 never; smaller hub always first |
| B. Lemma S (I) | CORRECT | every line checked. Used: b_j1 > 0, tau > 0, gamma_b > gamma_a, beta_j1 + gamma_k1 > 0. c > 0 and the single signs of beta, gamma are not used. 446 cases, 0 violations |
| B. Lemma S (II) | CORRECT | used: b_j2 > 0, tau >= t_1 > 0, beta_j2 + gamma_k2 > 0. 1,250 cases (324 with θ > 0), 0 violations |
| B. cases t_1 = t_2, j_1 = j_2 | CORRECT | 556 pairs on one hub, 1,438 with a shared B-corner in the test |
| B. Remark (1) | CORRECT | θ_j(a,b) <= 0 is the same inequality as Lemma P+; 0 of 446 cases (I) had θ <= 0. "Cover every pair" means: one necessary condition for each kind, not an exact rule |
| B. Remark (2), forbidden interval | CORRECT | follows from (I) and (II); T_j itself is also forbidden; for θ <= 0 every later hub is forbidden |
| B. Remark (3), exact rule on one B-corner | CORRECT AFTER REPAIR | proof below; state the end point. 3,957 cases, 446 exactly at t_b = T_j (all crossing), 0 disagreements |
| C. Rectangle rule and proof | CORRECT | every line checked; 1,041 crossing-free cases (279 with beta_j' < beta_j), 0 violations |
| D. Theorem E (late) | CORRECT | needs θ > 0, which the hypothesis gives. 140 full grids, largest family never above the bound, bound reached |
| D. Theorem E (early) | CORRECT | 200 full grids, same. Pak-type points with falling R_k: largest crossing-free part 6, 9, 10 = bound exactly |
| D. "|F| = sum of |K(t)|", order at one hub | CORRECT | only pairs on different hubs are used, so the order inside a hub is never needed. Count of the overlaps written out below |
| D. rising for ALL pairs needed? | yes, AFTER REPAIR of the wording | say "strictly"; control on a falling chain breaks the bound |
| E. own programs | done | z3 over rationals, files b461_*; no p941/p942 file opened |
| F1. splitting into about 2 n^(1/2) pieces | CORRECT | order by c, then c/(beta_min + gamma); equal values go to the good side. A falling piece is rising and steep for the SMALLEST beta only, not for every B-corner; Theorem E does not apply to it |
| F2. count n^(7/4), mirror | CORRECT AFTER REPAIR | only with a three-size bound for the pieces (error 1). Missing theorem stated below |
| F3. "By Theorem R the same holds for all sign patterns" | WRONG as to the exponent | n^(23/12) follows; "below n^2 by a fixed power" is right |
| F4 (a) (RPS) for this position | NOT CHECKED in full | follows for the rays of (PP); text of (RPS) not in my files |
| F4 (b) edge-disjoint triangles of a convex shape | CORRECT for (PP), conditional | faces with common heights have no circle; the second picture (eta_3 < 0) is taken from P825 3.3 |
| F4 (c) (LQ-B) "no" | CORRECT, conditional | P829 "In plain words" and P830 section 1; needs only P829 Theorem R |
| F4 (d) "only B is flat" closed | NOT CHECKED | the link is P825 3.4 (B344), UNREVIEWED there; M3 is not defined in my files |
| F5. "What it would NOT prove" | CORRECT, incomplete | add: not the other side patterns of the same three flats, not "one flat group, the other two free" (P825 Theorem F'') |
| G. sections 5 and 0 | CORRECT | "good rising chains: linear" is right only when every pair is rising; a good chain with falling pairs is not covered by Theorem E |

---

## 1. Section 2, derived again (item A)
d = y_2 - y_1 = (ζ, η, -χ, x). d·A_t = -χ + t x; d·B_j = P_j - ζ with P_j = b_j x - β_j η; d·C_k = ζ - Q_k with Q_k = c_k χ + γ_k η. "d < 0 on corners of 1 only, > 0 on corners of 2 only, 0 on shared" is (P), (Q), (A) of P941. Conversely from such a d: take any y_1, put h = y_1 on the corners of 1, y_2 = y_1 + d, h = y_2 on the other corners of 2. So the direct definition (linear y_1, y_2 and heights) is the same as an allowed d. With x > 0: χ >= t_1 x > 0, and dividing by χ gives exactly the lines b_j/τ + β_j s and c_k - γ_k s, τ in [t_1, t_2]. Back: x = 1, χ = τ, η = -sτ, ζ = zτ. Member point: s = (c_k - b_j/t)/(β_j + γ_k), positive exactly if b_j < c_k t. θ_j(a,b) = [c_a(γ_b + β_j) - c_b(γ_a + β_j)]/(γ_b - γ_a), so θ <= 0 is c_a/(β_j + γ_a) <= c_b/(β_j + γ_b): the condition of Lemma P+. θ falls when β grows (s_X > 0), so good for the smallest β means good for all. A chain along which c grows and c/(β_min + γ) strictly falls has γ strictly growing (from β_min + γ > 0), so it is "rising and steep" in the sense of section 2.
Program `b461_A_picture.py`, output `b461_A_output.txt`: 895 pairs (500 with a negative β or γ, 113 on one hub, 274 sharing the B-corner, 256 sharing the C-corner); crossing-free with 1 first 242, with 2 first 223, both 0, x = 0: 0; picture against direct definition: 0 disagreements; larger hub first: 0.

## 2. Remark (3): proof (item B)
Members (t_a, j, a), (t_b, j, b) on one B-corner, a, b a rising pair, t_a != t_b. The B-corner is shared, so z = B_j(τ)(s).
Let σ_k(τ) = (c_k - b_j/τ)/(β_j + γ_k) be the place where B-line j meets C-line k at time τ. B_j(τ)(s) < C_k(s) exactly if s < σ_k(τ).
- t_a < t_b (member on a first): needed is τ in (t_a, t_b) and s with C_b(s) < B_j(τ)(s) < C_a(s), that is σ_b(τ) < s < σ_a(τ). The B-line is steeper than both C-lines (β_j > -γ_a > -γ_b) and meets each once. If it is below X at s_X it meets C_b first, so σ_b < σ_a; if it is on or above X, σ_a <= σ_b. So the condition is b_j/τ < θ_j for some τ in (t_a, t_b): **θ_j > 0 and t_b > T_j**.
- t_b < t_a (member on b first): needed is σ_a(τ) < σ_b(τ) for some τ in (t_b, t_a), that is b_j/τ > θ_j: **θ_j <= 0, or t_b < T_j**.
So the pair is crossing-free exactly if neither t_a < t_b <= T_j nor T_j <= t_b < t_a (T_j = +infinity when θ_j <= 0). ∎
**Text ready to paste for remark (3):** "...the pair is crossing-free iff t_b is not between t_a and T_j(a,b), where T_j(a,b) itself counts as between and T_j(a,b) = +infinity if θ_j(a,b) <= 0 (then: iff t_b < t_a). [B461: proved; EXACT 3,957 cases, 446 of them with t_b = T_j, 0 disagreements.]"

## 3. Theorem E: the count written out, and what is needed (item D)
Order C by c. From (II) (late) for t < t': max K(t) <= min K(t'). A C-corner of K(t') that was used at an earlier hub must be min K(t'). So each hub except the first repeats at most one C-corner: sum |K(t)| <= |C| + |A| - 1. Members of one hub have different C-corners because no two members share two corners; that is all that is needed for |F| = sum |K(t)|. Only pairs on different hubs enter, and there the smaller hub is first (P924 Lemma 1), so the order inside a hub plays no part.
(II) is used for the pair (k_2, k_1) of every earlier and later member; if that pair is not rising, Lemma S says nothing (on a falling pair "later has the smaller c" is the allowed direction of Lemma P). So every pair must be rising.
**Text ready to paste:** "Let all c_k be different and γ grow strictly with c (every pair of C-corners is a rising pair) ..."; and in (late): "(this forces θ_j(a,b) > 0 for all of them)".
Programs `b461_E_theoremE.py` (full grids A x B x C, largest family by exact search), outputs `b461_E_*_output.txt`:

| case | sizes A, B, C | grids | bound | largest family (how often) | above bound |
|---|---|---|---|---|---|
| late, negative β or γ allowed | 3, 3, 3 | 60 | 5 | 4 (49), 5 (11) | 0 |
| late, negative allowed | 4, 2, 4 | 40 | 7 | 4 (28), 5 (10), 6 (2) | 0 |
| late | 3, 4, 3 | 40 | 5 | 4 (19), 5 (21) | 0 |
| early, negative allowed | 3, 3, 3 | 60 | 5 | 3 (1), 4 (30), 5 (29) | 0 |
| early, negative allowed | 4, 2, 4 | 40 | 7 | 4 (23), 5 (9), 6 (7), 7 (1) | 0 |
| early, all pairs good for all B | 3, 3, 3 | 60 | 5 | 4 (30), 5 (30) | 0 |
| early, all pairs good for all B | 3, 4, 3 | 40 | 5 | 4 (5), 5 (35) | 0 |
| control: middle (strongly steep, passing times among the hubs) | 3, 3, 3 | 60 | 5 | 3 (1), 4 (3), 5 (50), 6 (6) | 6 |
| control: late, one pair made falling | 3, 3, 3 and 4, 2, 4 | 100 | 5, 7 | never above | 0 (the proof does not cover it; no counterexample at these sizes) |

`b461_F_pak.py`, `b461_F_output.txt` (Pak / P822-type points, members (q^(2(j-k)), B_j, C_k), j - k even, m = 4, 5, 6):
- R_k growing (falling chain, good): 8, 13, 18 members, 0 crossing pairs; |A| + |C| - 1 = 6, 9, 10. So Theorem E is false without "rising".
- R_k falling (good rising chain): 2, 6, 17 crossing pairs; largest crossing-free part 6, 9, 10 = |A| + |C| - 1 exactly. Theorem E (early) holds and is sharp there.

## 4. Lemma S and rectangle rule: numbers (items B, C)
`b461_B_lemmaS.py`, `b461_B_output.txt`. 3,483 pairs on a rising pair (1,937 with a negative β or γ; 556 on one hub; 1,438 with a shared B-corner). (I): 446 crossing-free cases, 0 violations, 0 with θ <= 0. (II): 1,250 cases, 0 violations (926 of them have θ <= 0, where (II) says nothing). The rules are not sufficient for different B-corners: the inequality of (I) held in 130 crossing pairs, that of (II) in 317. Rectangle rule: 3,962 rectangles, 1,041 crossing-free with 1 first (188 on one hub, 680 with negative data), 0 violations.

## 5. Section 6 against the pages (item F)
**Is the position of P924 Part B the plane problem?** Yes, all of it. P924 Part B section 0: "B-corner j has f-gradient p = (1, beta_j)/b_j, C-corner k has g-gradient q = (-1, gamma_k)/c_k, a hub is a number t ... Rays: A (0,0,1,t), B (-p,0,1), C (-q,1,0)" and "Their t_x is 1/t here". P825 3.3: "c = (1, 0, p), b = (0, 1, q), p, q in R^3 arbitrary, a = (1, t, 0, 0, h) with t > 0". Dropping the height coordinate these are the same rays. **The position in which P942 works** (b, c, t > 0, β_j + γ_k > 0) is signs (+) of P829 after a shear (P924: "Signs (+) of P829 = all b, c, t, beta, gamma > 0"); it is one sign pattern, not all of (PP). The bridge is Theorem R.
In words for the shape: the hubs lie in a 2-plane, B in a hyperplane, C in a hyperplane (P825, helper 6, Lemma 0: "The projective words 'A on a line, B, C in planes' refer to the rays; for the vertices of the shape it is 2-plane / hyperplane / hyperplane"), and in addition t > 0, b = (0, 1, q), c = (1, 0, p): hubs and B on one side of the hyperplane of C, hubs and C on one side of the hyperplane of B (P825 3.4: "hubs and b's, hubs and c's lie on one side of it"). Point sets in the same three flats with other sides are NOT in (PP); my pages do not say what is known for them.

**F1.** Take the C-corners in the order of c (all different; equal c are removed by a small move, P924 Theorem R, first line of the proof) with the second number φ = c/(β_min + γ). A sequence of m numbers has a part of length at least m^(1/2) that does not fall or that falls strictly; taking such parts away one after the other gives at most 2 n^(1/2) pieces. "Does not fall" = (M1*) = good for every B-corner. "Falls strictly" = γ grows and every pair is steep for the smallest β. For a B-corner with larger β a pair (a,b) of such a piece is good as soon as β_j >= s_C(a,b) = z_X/s_X. So the falling pieces are mixtures in general; they are not "strongly steep", and neither Theorem E nor the numbers 7, 10, 13, ... of section 3 say anything about them.

**F2. The missing theorem, exactly (MS).** *There are C and δ > 0 with: hubs t > 0, B-corners b > 0, C-corners c > 0, β_j + γ_k > 0 for all j, k, all c different, c_k/(β_min + γ_k) strictly falling as c_k grows (β_min the smallest β of all B-corners present; no other condition on the β_j, so every pair of C-corners may be steep for some B-corners and good for others). Then every family of members with b_j < c_k t, no two sharing two corners, without a crossing pair and without a circle of three, has at most C(|A| + |B|)|C|^(1-δ) + C(|A| + |B| + |C|) members.* And the mirror statement (B and C exchanged, t and 1/t) for members with b_j > c_k t.
Why three sizes: a piece has n_i C-corners but n hubs and n B-corners. The trivial bound for it is n·n_i, which sums to n^2. A bound C n^(3/2) in the largest size gives 2 n^(1/2)·C n^(3/2) = 2C n^2; cutting A and B into groups of n_i gives C n^2 n_i^(-1/2) for a piece, worse than trivial when n_i is about n^(1/2), and all pieces can be that short (C-corners in grid position). With (MS): sum over pieces <= C·2n·(2 n^(1/2))^δ·n^(1-δ) + lower terms = C' n^(2-δ/2). The good pieces by P941 Theorem T (under (M1*), with P924 Theorem 5' for β >= 0): sum of 4.9 n n_i^(1/2) <= 4.9·2^(1/2) n^(7/4), plus 6 n^(3/2). So in signs (+): at most C''·n^(max(7/4, 2-δ/2)) descending members, the same for ascending ones; members with b_j = c_k t are removed by a small move of the hubs. The exponent 7/4 follows for δ = 1/2.
**Text ready to paste (section 6, the "If"):** "**If** for rising steep chains, mixtures of B-corners included, a bound is proved that gains in the size of the chain alone, C(|A||B||C|)^(1/2) + C(|A|+|B|+|C|) or at least C(|A|+|B|)|C|^(1-δ) + C(|A|+|B|+|C|) (a bound C n^(3/2) in the largest size is NOT enough: 2 n^(1/2) pieces times n^(3/2) is n^2), **then**: 1. in signs (+) every family without a circle of three has at most about n^(7/4) (in general n^(2-δ/2)) triangles."

**F3.** P924 section 2: "**Theorem R (signs): survives** ... for every whole R >= 2, L°(n) <= (2R)^2 L°_+(n) + 2n^2/R + n (L° = largest circle-free family; same for crossing-free families)". With L°_+(n) <= C n^(7/4) and R = n^(1/12): L°(n) <= C' n^(23/12). In general n^(2-d) becomes n^(2-d/3) (P830, B349: "Theorem R as it stands (K about n^(d/3)): exponent 2 - d/3"). B349's better count ("Best I can prove: exponent 2 - d/(1+d)", here 9/5) is written for families of members (common heights); it uses only splitting and dropping hubs, which circle-free families allow, but nobody has written it for them. Using the three sizes inside Theorem R (blocks have at most 2n/R + 1 gradients) I get n^(13/7) by a rough count; NOT checked.
**Text ready to paste (item 2):** "2. By Theorem R (P829; P924 section 2) every family without a circle of three in (PP), all sign patterns, then has at most about n^(23/12) triangles (Theorem R costs a part of the exponent: n^(2-d) becomes n^(2-d/3)); families of faces of one convex shape at most about n^(9/5) (P830, section 1)."

**F4.** Chain of links, with the sentences used:
- faces of one shape have no circle: P924 Part B section 1, "d = y_2 - y_1 ... Two members do not cross iff an allowed d exists ... Common heights would ask this for all partial sums of ONE chain". So λ_+(n) <= L°_+(n).
- (b), (c): P829, "Theorem R (reduction). For every whole K >= 1: lambda(n) <= (4K+4)^2 lambda_+(n) + 2n^2/K + 2n. So (PP) has only o(n^2) members if and only if it has for the signs (+)", and P829 "In plain words": "(B) Levels and edge-disjoint: open; it is the same as order n^2 in (PP)". P830 section 1: "lambda_+(n) <= C n^(2-d), 0 < d <= 1, implies at most C n^(2 - d/(1+d)) members in (PP); so any fixed d > 0 answers (LQ-B) with "no" and settles also M3 with only B planar (ledger O-B)". So with (MS): (PP) has at most C n^(23/12) members by P829 alone (one reader, B348), n^(9/5) by P830. (LQ-B) "no": follows. The exact text of (LQ-B) is on P828, which I do not have.
- (b) also needs the faces whose witness has eta_3 < 0: P825 3.3 says "(eta_3 < 0 is a second picture of the same kind; eta_3 = 0 costs nothing in general position.)", without proof on the page. Factor 2 at most if right.
- (d): P825 3.4, "**(PP) contains M3 with the hub set B in one plane** (ledger O-B, open): hubs (1, t0, w1, w2, 0), replace t0 by t0 + εw1, new coordinate e1 − (y2 − t0·y1)/ε; strict faces survive for small ε. (UNREVIEWED; EXACT test, 528 of 528 faces kept.) So a proof of o(n²) for (PP) settles O-B as well." This is the only link, it is unreviewed in my copy (a PC copy that may be older), and M3 is not defined on any page I have. I checked only that the linear map named there sends (1, t0 + εw1, w1, w2, 0) to the form (1, t, 0, *, *) and keeps the forms (0, 1, q), (1, 0, p). **Missing to decide (d):** the definition of M3 and the ledger line O-B, and a reader for P825 3.4.
- (a): for the rays of (PP), a family without a circle of three has at most C n^(23/12) members, so n^2 triangles contain a circle. **Missing:** the text of (RPS) (P921). If it speaks of "one group on a line" without planes for B and C, or without the side conditions, section 6 proves less than it.
**Text ready to paste (item 3, first sentence):** "So "rock, paper, scissors" would be a theorem for the plane problem (PP): hubs on a line, B in one plane, C in another (as rays), hubs strictly between the two points where their line meets these planes, B and C on the sides of (PP): order n^2 triangles there always contain a circle of three."

**F5.** Right. Add: it would also not prove anything for point sets in the same three flats with other sides (hubs or B on both sides of the hyperplane of C, and so on), nor for "one group in a 2-plane, the other two free" (P825 Theorem F''). I could not check the statements about the 47-triangle grid, the 5 x 9 grid and the value 1/8.

## 6. Other remarks (item G)
- Lemma S needs β_j + γ_k > 0 only for the two members' own pairs (j_1, k_1), (j_2, k_2); c > 0 is not used at all.
- Remark (1), "together cover every pair": for a falling pair with the later triangle on the smaller c, and for a good rising pair in case (II), no lemma gives any condition. Good and steep depend on the B-corner of the member named in the rule (j_1 in (I), j_2 in (II)).
- Section 5, first bullet: right for chains in which every pair is rising and good for every B-corner. A good chain in the sense of (M1*) may contain falling pairs; then only P941 Theorem T applies. The pieces of section 6 are of that wider kind.
- Section 5, "both ends": the two ends are conditions on the hubs of the family as well as on the chain (t_min, t_max), so they are not kinds of chain; a piece of the splitting is in neither end in general.

## 7. Not checked
Section 1 and section 3 of P942 (reader B460's report; the builder, its model, the table, "agreement" with 3M - 2). The Project pages themselves (I had extracts and a PC copy). P830 part 2 (proofs of the helpers) and B349's halving. P924 Theorems 5, 5', Lemma J (read, not derived again). The statements quoted from P828, P921, the ledger (O-B), M3. The count n^(13/7) above. Whether "late with one falling pair" can break the bound at larger sizes. Sizes above 4 hubs x 4 C-corners for Theorem E. My own proofs in parts 2, 3, 5 have had no reader.

## 8. Files (all in /home/claude/reader_B461/, cloud workspace; nothing on the PC)
`b461_core.py` (direct definition with heights, picture test), `b461_A_picture.py`, `b461_B_lemmaS.py`, `b461_E_theoremE.py`, `b461_F_pak.py`; outputs `b461_A_output.txt`, `b461_B_output.txt`, `b461_E_<case>_<sizes>_output.txt` (10 files), `b461_F_output.txt`. No program ran longer than 5 minutes. No p941_* or p942_* file was opened.
