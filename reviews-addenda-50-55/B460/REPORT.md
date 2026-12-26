# Cold reader B460: report on P941, sections 1, 3 and 4 (2026-12-25)

**Gap or error found: no error in any proof; ONE small gap at a junction, repairable with one word.** P941 ("The same under (M1\*)") sends a family with smallest β equal to 0 into P924's Theorem 5′, which is printed for signs (+), that is all β > 0. The proof of Theorem 5′ uses only β_j ≥ 0 and γ_k > 0, so the repair is to say so (part 8.5). Also: Corollaries 1 and 2 of P941 are false as printed in a side case (same C-corner) and need three words each; three more small additions in part 4. No count changes.
**Could I read P924: not the Project page (no Projects tool in this session), but the word-for-word extract of Part B that the coordinator put into my folder (`P924_partB_extract.md`).** With it: Lemma J, Theorem 5 and Theorem 5′ are CORRECT, line by line (part 8), and Theorem 5 gives exactly what Theorem T of P941 uses.
**Before the extract came** I had derived a jump lemma of my own (Lemma J′, part 3) and the same bound from it. Lemma J′ turns out to be a special case of P924's Lemma J (part 8.6). EXACT tests of Lemma J as printed: 316 pairwise crossing-free triples with its hypotheses, none has common heights.

All programs are my own, written from the definitions (common heights decided by z3 with rational numbers). I did not open any p941_\* file.

## 1. Verdict table

| item | verdict | remark |
|---|---|---|
| a. formulas (P), (Q), (A); x ≠ 0; x > 0 if t_1 < t_2 | **CORRECT** | Derived by hand from the rays (part 2). EXACT: definition, "d on the corners" and the printed formulas agree on every pair compared (20,500 pairs, 0 disagreements); on every crossing-free pair exactly one sign of x is possible, and it is x > 0 when t_1 < t_2 (0 exceptions). |
| b. Lemma P | **CORRECT** | Every line of the proof holds; only β_j + γ_k > 0, t, c > 0 and γ_k1 ≥ γ_k2 are used. EXACT tests: 0 failures (part 5). |
| b. Corollary 1 | **CORRECT AFTER REPAIR** | As printed it is false for two members of one hub with the SAME C-corner (they are crossing-free: 210 of 210 in my test, and their c is equal). Add "with different C-corners". Inside section 4 this is already excluded ("no two share two corners"), so nothing later is touched. |
| b. Corollary 2 | **CORRECT AFTER REPAIR** | As printed it is false for k_1 = k_2 (same B- and C-corner on two hubs: crossing-free in 197 of 197 cases; then c_k2 = c_k1). Add "k_1 ≠ k_2". Again excluded in section 4. |
| b. Corollary 3 | **CORRECT** | It is Lemma P for y and x⁺ plus counting; it needs y, x, x⁺ in one crossing-free family, which the text has. |
| c. Lemma P⁺ and its proof | **CORRECT** | Checked line by line, including the case γ_k1 = γ_k2 (then no crossing-free pair with 1 before 2 exists at all; the proof's first line gives this). |
| c. "same as (M1\*)" | **CORRECT AFTER REPAIR (small)** | The condition is c_k2(β+γ_k1) ≥ c_k1(β+γ_k2), i.e. (c_k2 − c_k1)·β ≥ c_k1γ_k2 − c_k2γ_k1; the left side grows with β, so the smallest β is the only one that matters. Repair: (M1\*) must also say "all c_k different" (as (M1) does), otherwise ranks and Corollary 2 are not defined. |
| c. (M1) ⇒ (M1\*); (M1′) with all β_j ≥ 0 ⇒ (M1\*) | **CORRECT** | Second one with (M1′) read as "c_k2·γ_k1 ≥ c_k1·γ_k2 whenever c_k1 < c_k2, all γ > 0" (this is the wording of P924, seen in the extract). |
| d. Theorem D | **CORRECT** | All steps: telescoping (sum of the falls of one B-corner ≤ \|C\| − 1), kinds (a), (b), (c), falls ≥ 0, 1, …, a_t − 1, and S ≤ \|A\| + (2\|A\|\|B\|\|C\|)^(1/2). Details in part 2. Checked on 42 families (part 5). |
| e. Theorem T: does Theorem 5 apply to the members of depth ≤ D | **CORRECT** (P924's text read, part 8.3) | The subfamily keeps (M1), "descending", "no circle", "no two share two corners"; depth and rank are both counted in the same full set C, which is what the count needs (my proof of the quoted bound in part 3 uses exactly this). |
| e. arithmetic of the constant | **CORRECT** | D = ⌈(\|B\|\|C\|/\|A\|)^(1/2)⌉ gives D\|A\| ≤ (\|A\|\|B\|\|C\|)^(1/2) + \|A\| and \|B\|\|C\|/(D+1) ≤ (\|A\|\|B\|\|C\|)^(1/2); total (2√2 + 2)(…)^(1/2) + 2\|A\| + \|B\|; 2√2 + 2 = 4.83 < 4.9. |
| e. corollary on several chains | **CORRECT AFTER REPAIR (small)** | The split is legitimate (put each C-corner in the class "length of the longest rising chain that ends at it"; inside a class no corner has both c and γ larger than another, which is (M1)). The sum is right (Σ\|C_i\|^(1/2) ≤ (r\|C\|)^(1/2)). Repair: say "all c_k different" and "no two members share two corners". |
| f. "The same under (M1\*)" | **CORRECT AFTER REPAIR (one word, part 8.5)** | Theorem 5′ is printed for all β > 0; after the change the smallest β is 0. Its proof uses only β ≥ 0, γ > 0, so say that. The change is the linear map (x_1,x_2,x_3,x_4) → (x_1, x_2 − β_min·x_1, x_3, x_4): hubs fixed, β_j → β_j − β_min ≥ 0, γ_k → γ_k + β_min > 0, b, c, t unchanged, so "descending", depth and common heights are unchanged and (M1\*) becomes "c/γ does not fall". My proof in part 3 works under (M1\*) directly, without this change. |
| g. Lemma J, Theorem 5, Theorem 5′ on P924 | **Lemma J: CORRECT. Theorem 5: CORRECT. Theorem 5′: CORRECT** (it holds for β ≥ 0, γ > 0) | From the extract, part 8: Lemma J derived again, claim and count checked line by line. EXACT test of Lemma J as printed: 316 of 316. My own Lemma J′ (part 3) is a special case of Lemma J. |
| h. mirror remark | **CORRECT**, one word to add | The map (x_1,x_2,x_3,x_4) → (−x_1, x_2, x_4, x_3) sends A_t to t·A_(1/t), B_j to a C-corner (c, γ) = (b_j, β_j), C_k to a B-corner (b, β) = (c_k, γ_k); "descending" becomes b_j > c_k·t; (M1) becomes "the points (b_j, β_j) form a falling chain". In the mirrored bound \|B\| and \|C\| change places (last term \|C\|, not \|B\|). EXACT: 400 of 400 random sets of 2 or 3 members agree with their mirror. |

## 2. Notes to items a, b, d (what I derived by hand)

**a.** With d = (ζ, η, −χ, x): d·A_t = t·x − χ, d·B_j = P_j − ζ, d·C_k = ζ − Q_k. Common heights of two members exist exactly if such a d = y_2 − y_1 is < 0 on the corners of 1 only, > 0 on the corners of 2 only, 0 on shared ones (one direction: subtract; other direction: y_1 = 0, y_2 = d, h = 0 on the corners of 1 and h = d on the others). This gives (P), (Q), (A) as printed. If x = 0: (A) forces equal hubs and χ = 0; then (P), (Q) give (β_2+γ_2)η ≤ 0 ≤ (β_1+γ_1)η, so η = 0, ζ = 0, d = 0, impossible for two different members. If t_1 < t_2: t_1x < χ < t_2x gives x > 0. The set of all d is convex and x ≠ 0 on it, so the sign of x is the same for all d: "exactly one comes before the other" is right.

**d.** (i) Members of one B-corner lie on different hubs and have different C-corners (no two share two corners), so Corollary 2 applies to each consecutive pair: ranks fall strictly; Σ falls = rank κ_first − rank κ_last ≤ |C| − 1. (ii) Kind (b): depth ≤ fall, so a member of depth > D has fall ≥ D+1; their number times (D+1) is at most the sum of all falls < |B||C|. (iii) Kind (c): the a_t members of hub t have different C-corners of rank ≥ ℓ, each κ⁺ has rank ≤ ℓ, so the i-th smallest fall is ≥ i − 1; Σ_t a_t(a_t−1)/2 < |B||C|; with Σa_t² ≥ S²/|A|: S² − |A|S − 2|A||B||C| < 0, so S < (|A| + (|A|² + 8|A||B||C|)^(1/2))/2 ≤ |A| + (2|A||B||C|)^(1/2). Right. (For D = 0 the theorem says nothing new: a family has at most |B||C| members anyway.)

## 3. My own derivation of a jump lemma (written BEFORE the extract of P924 arrived; for P924's own Lemma J see part 8)

Signs as on P941: t, b, c > 0, every β_j + γ_k > 0. Position (M1) or (M1\*), all c different.

**Lemma J′.** Let T1 = (t, j, k_1), T2 = (t, j_2, k_3), T3 = (s, j, k_2) be descending members with s < t (T1 and T2 on one hub, T1 and T3 on one B-corner), and
 (a) c_k1 < c_k2 < c_k3, (b) b_j2 ≥ c_k2·t (the C-corner of T3 is NOT one of those counted in the depth of T2).
Then the three members have no common heights (two of them cross, or the three form a circle).

*Proof.* Suppose they have: y_1, y_2, y_3. Put d′ = y_1 − y_2, d″ = y_2 − y_3, d = y_1 − y_3 = d′ + d″, each written (ζ, η, −χ, x). These are the pair differences of P941 section 1 for (T2,T1), (T3,T2), (T3,T1).
Signs of x: x″ > 0 and x > 0 because s < t. x′ > 0: otherwise T1 comes before T2, c_k1 < c_k3, and Lemma P (or P⁺) gives b_j2 > c_k3·t, but T2 is descending.
Divide each by its x: a point (μ, ζ, τ) = (η, ζ, χ)/x; call them p′, p″, p. Because x = x′ + x″ and the other coordinates add too, **p lies on the segment from p′ to p″**. For a ray write f for its value at such a point: f_A(t) = t − τ, f_B = b_j − β_jμ − ζ, f_B′ = b_j2 − β_j2μ − ζ, f_Ck = ζ − c_kτ − γ_kμ (all are functions of the form "number + linear"). The sign conditions read:
 at p′: τ = t, f_B > 0, f_C1 > 0, f_B′ < 0, f_C3 < 0;
 at p″: τ > s, f_B < 0, f_C2 < 0, f_B′ > 0, f_C3 > 0;
 at p: f_B = 0 and f_C2 < 0.
Abbreviations: u = b_j2 − c_k2t ≥ 0 by (b); v = c_k3t − b_j2 > 0 (T2 descending); w = b_j2 − b_j > 0 (b_j < c_k1t < c_k2t ≤ b_j2); δ = β_j − β_j2; e = b_j2 − c_k3s; Δ = γ_k2 − γ_k3; κ = c_k3 − c_k2 > 0; G2 = β_j2 + γ_k2, G3 = β_j2 + γ_k3, H3 = β_j + γ_k3 (all three > 0). Note G2 = G3 + Δ and H3 = G3 + δ.
Step 1. At p′: f_B + f_C1 > 0 says (β_j + γ_k1)μ′ < b_j − c_k1t < 0, so μ′ < 0. f_B − f_B′ > 0 says w < δ·(−μ′), so δ > 0. f_B′ + f_C3 < 0 says G3·(−μ′) < v. Together **G3·w < δ·v**.
Step 2. At p″: f_C3 − f_C2 > 0 says κτ″ < Δμ″; by (M1) Δ ≥ 0 (under (M1\*): Lemma P⁺ says Δ < 0 cannot occur), so Δ > 0 and μ″ > 0. f_B′ + f_C3 > 0 says G3μ″ < b_j2 − c_k3τ″. With τ″ > s: κ·s·G3 < Δ·(b_j2 − c_k3τ″) < Δ·e. So **e > 0 and G3·s·κ < Δ·e**.
Step 3. Two identities between these functions (each is a linear relation between five of the rays; checked by computer algebra, `b460_J_algebra.py`):
 (I1) f_B + α·f_A(t) = λ_1 f_B′ + λ_2 f_C2 + λ_3 f_C3, with λ_2 = (δv − G3w)/(G2v + G3u), λ_3 = (λ_2u + w)/v, λ_1 = 1 + λ_2 + λ_3, α = λ_2c_k2 + λ_3c_k3;
 (I2) ν_2 f_C2 + a·f_A(s) = f_B + ν′ f_B′ + ν_3 f_C3, with ν_2 = (H3e + G3(s·c_k3 − b_j))/(Δe − G3sκ), ν′ = (ν_2sκ + s·c_k3 − b_j)/e, ν_3 = ν_2 + 1 + ν′, a = ν_3c_k3 − ν_2c_k2.
By steps 1, 2, by (b) (u ≥ 0) and because T3 is descending (b_j < c_k2s < c_k3s), all of λ_1, λ_2, λ_3, ν_2, ν′, ν_3, a are > 0.
Step 4. **ν_2 > λ_2**: ν_2 > H3e/(Δe) = (G3 + δ)/Δ and λ_2 < δv/(G2v) = δ/(G3 + Δ) (here u ≥ 0 is used again), and (G3 + δ)(G3 + Δ) > δΔ.
Step 5. Let Φ = f_C2 − f_B/λ_2. At p′ (f_A(t) = 0), by (I1): λ_2Φ = −λ_1f_B′ − λ_3f_C3 > 0. At p″ (f_B < 0, 1/λ_2 > 1/ν_2), by (I2): Φ > f_C2 − f_B/ν_2 = (ν′f_B′ + ν_3f_C3 − a·f_A(s))/ν_2 > 0, since f_A(s) = s − τ″ < 0. Φ is "number + linear", so Φ > 0 on the whole segment, in particular at p. But at p: Φ = f_C2 − 0 < 0. Contradiction. ∎

Remarks. (1) Without (b) the lemma is false: P941's own example in section 5 (three triangles on seven points) has common heights (EXACT, my program) and b_j2/t = 3.5 < c_k2 = 7.75. In my random test, triples with (a) but without (b) have common heights in 436 of 642 pairwise crossing-free cases. (2) The condition on the γ is needed: with arbitrary γ, 79 of 118 pairwise crossing-free triples with (a), (b) have common heights. (3) Test only, not proved: the conclusion also held when T1 was not descending (170 of 170) and when T1 had a B-corner of its own (83 of 83).

**The count (what P941 quotes as Theorem 5 and Theorem 5′).** Let F be a family of descending members in position (M1) or (M1\*), no two sharing two corners, every three with common heights, every member of depth ≤ D (D ≥ 1 whole; depth and rank counted in a set C that contains all C-corners used). Then |F| ≤ (2|A||B||C|)^(1/2) + D|A|.
*Proof.* For a member x = (t, j, κ) let r⁻(x) be the rank of the C-corner of the previous member of B_j (the one on the next smaller hub), and r⁻(x) = |C| + 1 if x is the first member of B_j. By Corollary 2 the number rise(x) = r⁻(x) − rank κ is ≥ 1, and for each B-corner the rises add up to at most |C|; in all Σ rise ≤ |B||C|.
Fix a hub t and let T2 = (t, j_2, k_3) be its member with the largest c (Corollary 1: its first member). Its depth is ≤ D, so at most D − 1 C-corners other than k_3 have b_j2/t < c < c_k3; they are the ones just below k_3 in rank. Let x = (t, j, κ) be another member of the hub and x⁻ = (s, j, κ⁻) the previous member of B_j. By Corollary 2, c_κ < c_κ⁻. If c_κ⁻ < c_k3, Lemma J′ (T1 = x, T3 = x⁻) forbids b_j2 ≥ c_κ⁻·t, so κ⁻ is one of those D − 1 corners. In every case (also if x is a first member) r⁻(x) ≥ rank k_3 − (D − 1), so rise(x) ≥ (rank k_3 − rank κ) − (D − 1). The other members of hub t have different C-corners below k_3, so the i-th of them from the top has rank k_3 − rank κ ≥ i and rise ≥ i − D + 1. Set aside T2 and the next D − 1 members: at most D per hub. The remaining m_t members of hub t have rises ≥ 1, 2, …, m_t. So Σ_t m_t(m_t + 1)/2 ≤ |B||C|, Σ m_t² ≤ 2|B||C|, (Σ m_t)² ≤ |A|·Σ m_t² ≤ 2|A||B||C|. ∎
This is the bound used in Theorem T, with depth "counted in all of C", as P941 says its proof needs.

## 4. Repairs, ready to paste

1. Corollary 1: "Two descending members of one hub **with different C-corners** that do not cross: the one that comes first has the larger c."
2. Corollary 2: "If (t_1, j, k_1) and (t_2, j, k_2), t_1 < t_2, **k_1 ≠ k_2**, do not cross and the first is descending, then c_k2 < c_k1."
3. (M1\*): "**all c_k different, and** c_k/(β_min + γ_k) does not fall when c_k grows."
4. Corollary (several chains): "Without (M1), **all c_k different, no two members sharing two corners**: let r be …" (rest unchanged).
5. Mirror: "… the same for members with b_j > c_k t when the points (b_j, β_j) form a falling chain, or split into few falling chains, **with |B| and |C| exchanged in the bounds** (last term |C|)."
6. "What is used", last sentence (optional): "Theorem T: in addition the bound (2|A||B||C|)^(1/2) + D|A| for members of depth ≤ D; reader B460 could not read P924 and proved this bound independently (jump lemma J′: T1 = (t, j, k_1), T2 = (t, j_2, k_3), T3 = (s, j, k_2), s < t, c_k1 < c_k2 < c_k3, b_j2 ≥ c_k2·t, all descending: no common heights), also under (M1\*)."

7. P924, Theorem 5′, first line: "**b, c, t > 0, all β_j ≥ 0, all γ_k > 0** (the proof uses no more), different c's, and (M1′): …". And P941, "The same under (M1\*)": after "then all β ≥ 0, all γ > 0 and (M1\*) becomes (M1′)" add "**; the proof of Theorem 5′ uses only β_j ≥ 0 and γ_k > 0, so it applies although the smallest β is now 0**".
8. P924, Theorem 5, statement: add "no two members share two corners" (it is used for "at most D not good members at each hub").

## 5. Numbers from my programs (all EXACT, rational arithmetic with z3, unless marked FLOAT)

**Pairs.** "pairs" = random pairs drawn; "crossing-free" = the two have common heights (decided from the definition); "with hypothesis" = crossing-free pairs to which the statement applies; "failures" = pairs that violate it.

| test (seed) | pairs | crossing-free | with hypothesis | failures |
|---|---|---|---|---|
| Lemma P, (M1), two hubs, all corners different (11) | 23,059 | 1,500 | 1,500 | 0 |
| Lemma P, (M1), two hubs, shared B-corner (12) | 17,933 | 1,500 | 1,500 | 0 |
| Lemma P, (M1), one hub; 15% with shared B-corner (13 and 23) | 4,464 + 22,034 | 3,000 + 14,910 | 182 + 900 = 1,082 | 0 |
| Lemma P, (M1), β or γ may be negative with β + γ > 0, one or two hubs (14 and 24) | 3,781 + 10,818 | 1,500 + 4,395 | 188 + 700 = 888 (552 of them with a negative β or γ) | 0 |
| control: γ_k1 < γ_k2, no (M1) (15) | 3,488 | 1,500 | 503 | 436 (so (M1) is needed) |
| Corollary 2, k_1 ≠ k_2 (16) | 5,646 | 3,000 | 2,287 (first member descending) | 0 |
| Corollary 1, different C-corners (17) | 5,043 | 3,000 | 1,779 (both descending) | 0 |
| pairs that share two corners (18) | 600 | 600 (same B and C: 197; same hub and C: 210; same hub and B: 193) | – | this is why Corollaries 1 and 2 need "different C-corners" |
| Lemma P⁺, condition true, γ_k1 < γ_k2 (19) | 6,000 | 1,358, all on one hub and all with 2 before 1 | 0 with 1 before 2, as the lemma says | 0 |
| Lemma P⁺, condition true, any order of γ, negative β, γ allowed (20 and 25) | 5,240 + 27,653 | 1,500 + 7,771 | 269 + 1,300 = 1,569 (981 of them with a negative β or γ) | 0 |
| control: condition of P⁺ false (21) | 2,250 | 1,500 | 1,313 | 1,107 (so the condition is needed) |

On one hub only a small part of the crossing-free pairs has "the earlier member has the smaller c", so the one-hub row of Lemma P (1,082) and the row with negative values (888) stay below the 1,500 pairs with hypothesis that were asked for; all other rows reach it. Item a: on 20,500 pairs the definition, the "d on the corners" form and the printed formulas (P), (Q), (A) gave the same answer (0 disagreements); on all crossing-free pairs of all runs exactly one sign of x was possible, and x > 0 whenever t_1 < t_2 (0 exceptions).

**Families.** 42 random crossing-free families of descending members in position (M1), no two sharing two corners, built greedily from random parameters (5 to 7, in six cases 8 to 10, hubs, B-corners and C-corners; two trial families from 4 to 6), sizes 8 to 12 (I did not get beyond 12 with this simple method). 386 members; all 1,613 pairs checked again from the definition.

| check | cases | failures |
|---|---|---|
| Lemma P on pairs of the families (1 before 2, c_k1 < c_k2) | 94 | 0 |
| Corollary 1 (pairs on one hub) | 186 | 0 |
| Corollary 2 (consecutive members of a B-corner; also all later ones) | 173 | 0 |
| Corollary 3 (overlapping members: b_j/t > c_κ⁺ and depth ≤ fall) | 5 | 0 |
| sum of the falls ≤ \|B\|(\|C\| − 1), with all C-corners and with the used ones | 42 families | 0 |
| falls of the non-overlapping non-last members of a hub are ≥ 0, 1, 2, … | 236 hubs | 0 |
| Theorem D for D = 0, 1, 2 (depth in all C-corners, and in the used ones) | 252 | 0 |

Theorem D is far from tight here: at most 12 members are deeper than D, the bounds lie between 27 and 116 (the square root in the bound is FLOAT; everything else EXACT). Depths up to 10 occur. For information: 138 of the 4,066 triples in these families are circles of three.

**Jump lemma J′ (my reconstruction).** Random triples with (a), (b), all three descending:

| position | triples with the hypotheses | of these pairwise crossing-free | no common heights (as the lemma says) | common heights (failures) |
|---|---|---|---|---|
| (M1) (seeds 7, 8) | 13,035 | 367 | 367 | 0 |
| (M1′): c/γ does not fall, some γ rises, all β > 0 (seeds 7, 8) | 15,269 | 242 | 242 | 0 |
| (M1), T1 not required to be descending (test only) | 6,121 | 170 | 170 | 0 |
| (M1), T1 with a B-corner of its own (test only) | 2,797 | 83 | 83 | 0 |
| control: no condition on the γ | 2,638 | 118 | 39 | 79 |

Before I had the statement: 669 pairwise crossing-free triples with (a) only, sorted by how many of k_1, k_2 lie in the depth range of T2: none (that is (b)): 27 circles, 0 with common heights; one: 110 and 99; both: 96 and 337. The two identities of the proof hold identically (computer algebra).

Other: the two explicit examples of P941 section 5 are right (EXACT: common heights yes; depths 2 and 1; depths 1, 3, 2; (M1) holds). Mirror: 400 of 400 sets agree.

## 6. What I did not check

- P924: I read the extract in my folder (sections 0, 1, Lemma J, Theorem 5, Theorem 5′), not the Project page; I could not compare the two. Lemmas K, J\*, K\* and the rest of P924 were not read. My part 3 is new text by me and has had no reader.
- Whether Theorem 5′ itself (not only its proof step) fails for a family with a negative β under (M1′): not tested; only step (1) was shown to fail.
- P941 sections 0, 2, 5 (except the two examples), 6, 7: not under review; the tables of section 6 and the claims about P822 points and the 47-triangle grid were not recomputed.
- Theorem D and Theorem T are far from tight on my random families (8 to 12 members; the bounds are 27 to 83), so the family runs test the lemmas and the intermediate facts, not the sharpness. Kind (b) (overlapping members) occurred only 5 times in the families; Corollary 3 is covered mainly by the Lemma P tests.
- I did not prove the two extra observations in remark (3) of part 3.
- Note: the code tool showed me, unasked, the first lines of another worker's file `results/p942_trop.py` (a later page's search program). I did not use it. No p941_\* file was opened.

## 7. Files (all in /home/claude/reader_B460/)

Programs: b460_core.py, b460_pairs.py, b460_driver.py, b460_families.py, b460_J_explore.py, b460_J_cert.py, b460_J_test.py, b460_J_algebra.py, b460_mirror.py, b460_examples.py, b460_J924_test.py, b460_M1p_negbeta.py. Outputs: b460_pairs_\*_output.txt, b460_driver_log.txt, b460_families_seed\*_output.txt, b460_J_\*_output.txt, b460_mirror_output.txt, b460_J924_test_\*_output.txt, b460_M1p_negbeta_output.txt, \*_stdout.txt. Text: b460_part8.md (the same as part 8 here). Report: REPORT.md.

## 8. P924 read (added after the extract `P924_partB_extract.md` was put into my folder; I read the extract, not the Project page itself)

P924 writes d = (x, η, ζ, χ); the functions P_j, Q_k and the rules (P), (Q), (A) are the same as on P941. P924's names: T1 = (t, j, k), T2 = (t, j_2, k_2), T3 = (t_3, j, k_3). (In my part 3 the C-corner of T2 is called k_3 and that of T3 is k_2; below I use P924's names.)

**8.1 Lemma 1 (i). CORRECT.** Same argument as my note to item a. (Part (ii) is not used in what follows.)

**8.2 Lemma J, derived again. CORRECT as printed**, statement and proof. It needs only β_j + γ_k > 0; no (M1), no "descending".
In my words. Suppose the three have common heights. Then there are d for (T2,T1) and d′ for (T3,T2) with d + d′ allowed for (T3,T1). x > 0 (T2 before T1), x′ > 0 (t_3 < t), χ = t·x, χ′ = τ·x′ with t_3 < τ < t. Let U = P_j(d) − ζ; U > 0 because B_j is a corner of T1 only.
 (1) B_j2 is a corner of T2 only: P_j2(d) < ζ = P_j(d) − U, that is (b_j2 − b_j)x + s·η < −U, with s = β_j − β_j2.
 (2) B_j is shared by T3 and T1: ζ + ζ′ = P_j(d) + P_j(d′), so ζ′ = P_j(d′) + U. C_k2 is a corner of T2 only: Q_k2(d′) < ζ′. Together (β_j + γ_k2)·η′ < (b_j − c_k2τ)x′ + U, that is η′ < m(j,k_2;τ)·x′ + U/D2.
 (3) C_k3 is a corner of T3 only, B_j shared: P_j(d + d′) < Q_k3(d + d′), that is η + η′ > m(j,k_3;t)·x + m(j,k_3;τ)·x′.
 (3) minus (2): η > m(j,k_3;t)·x + [m(j,k_3;τ) − m(j,k_2;τ)]·x′ − U/D2 ≥ m(j,k_3;t)·x − U/D2. The square bracket is ≥ 0 by (a): both m are of the form "number + number·u", (a) holds at u = t_3 and u = t, so it holds at τ between them.
 Put this into (1), using s > 0: [(b_j2 − b_j) + s·m(j,k_3;t)]·x + U·(1 − s/D2) < 0. The bracket is the height of line B_j2 above line B_j at the point where B_j meets C_k3 at time t; there B_j = C_k3, and (b) says this point is left of the point where B_j2 meets C_k3, so B_j2 is not below C_k3 there: bracket ≥ 0. And 1 − s/D2 = (β_j2 + γ_k2)/D2 > 0. So the left side is > 0. Contradiction. ∎
Every line of P924's proof agrees with this (its inequalities (2), (3) are written with ≤, ≥ where < , > hold; that does no harm).
EXACT test of the lemma as printed (`b460_J924_test.py`; β, γ negative in half of the draws, β + γ > 0): 24,281 triples with β_j > β_j2, (a), (b); in 10,463 of them T2 comes before T1; of these 316 are pairwise crossing-free (84 with a negative β or γ) and **all 316 have no common heights** (in the others a pair with T3 crosses). Controls: (a) violated: 69 of 70 pairwise crossing-free triples have common heights; (b) violated: 12 of 13; β_j ≤ β_j2: 17 of 17. So none of the three conditions can simply be dropped.

**8.3 Theorem 5, proof read line by line. CORRECT.**
- "Not good: at most D at each hub": right, because members of one hub have different C-corners. (This uses "two members share at most one corner", which P924 says inside the proof of Lemma 1; it would be good to say it in the statement of Theorem 5.)
- Claim, first line: depth of T2 ≤ D means that the C-corners counted are the top ones K(t), K(t) − 1, …, at most D of them; so every k′ ≤ K(t) − D has c_k′·t ≤ b_j2. This gives c_k3·t ≤ b_j2 and c_k·t ≤ b_j2 (T1 good), hence b_j < c_k·t ≤ b_j2. Right. Here it matters that depth and the numbering use the same set C; they do.
- "T2 before T1": right, both for X > 0 ((M1) gives H > 0, T2 descending gives H < 0) and X = 0.
- "β_j > β_j2": right (η < 0 from T1 descending; b_j2 > b_j).
- (b) of Lemma J: right (bracket ≥ 0 because c_k3·t − b_j ≤ b_j2 − b_j and 0 < s/D3 < 1; if c_k3·t − b_j ≤ 0 it is trivial).
- (a) of Lemma J: right (b_j < c_k3·t_3 ≤ c_k3·u, c_k2 > c_k3, D3 ≥ D2 > 0 by (M1)).
- Count: right. For consecutive good members of B_j (falling hubs) the claim gives k_(i+1) ≥ K(t_i) − D + 1, so the numbers K(t_i) − k_i − D + 1 (each ≥ 1) add up to at most |C| − k_1 − D + 1 ≤ |C| − 1; at a hub they are different whole numbers ≥ 1, so their sum is ≥ g(g+1)/2; Σg² ≤ 2|B||C|; Σg ≤ (2|A||B||C|)^(1/2). With the members that are not good: + D|A|.
- **Does it give what P941, Theorem T uses? YES.** Depth is defined with "k′ in C" and the proof numbers all of C; nothing asks that every corner of C is used by the family. The members of depth ≤ D of a bigger family F are again a circle-free family of descending members in position (M1), with K(t) taken inside the subfamily; so the bound holds for them with the full |A|, |B|, |C|. P941's sentence "depth is counted in all of C, as its proof needs" is right.

**8.4 Theorem 5′, proof read line by line. CORRECT**, and it uses less than it asks for.
- (M1) ⇒ (M1′): right for γ > 0.
- Step (1): right. Where signs are used: "(β_j + γ_k)|H| < (c_k·t − b_j)X, so |H| < c_k·t·X/γ_k" needs β_j ≥ 0, b_j > 0, γ_k > 0.
- Step (2): right. "1 ≤ r ≤ γ_k2/γ_k3" needs β_j ≥ 0 and γ_k3 > 0; "r·c_k3·u − b_j ≥ r(c_k3·u − b_j)" needs r ≥ 1, b_j > 0.
- "The rest and the count do not use (M1)": right (I went through β_j > β_j2, (b) and the count again).

**8.5 Are signs (+) needed in Theorem 5′? (question 4)**
- The proof uses exactly: b, c, t > 0, **all β_j ≥ 0, all γ_k > 0** (and so β_j + γ_k > 0). β_j = 0 is allowed; "β_j > 0" is never used.
- β_j + γ_k > 0 alone, with (M1′), is NOT enough: step (1) is then false. EXACT (`b460_M1p_negbeta.py`): two descending members of one hub, γ > 0, (M1′) true, γ_k < γ_k2, β_j negative: in 423 of 478 crossing-free pairs T1 comes before T2 (in none of these 423 does the condition of Lemma P⁺ hold); with β_j ≥ 0 (one fifth of them exactly 0): 0 of 723.
- So P941's way is the right one: with only β_j + γ_k > 0 the condition must be (M1\*), and the shear turns it into (M1′) with all β ≥ 0, smallest β equal to 0, all γ > 0.
- **Small gap at this junction:** Theorem 5′ as printed asks for signs (+), which P924 section 0 defines as all β, γ > 0; after the shear one β is 0, so the theorem as printed does not literally apply. Repair (one word, proof unchanged): in Theorem 5′ write "b, c, t > 0, all β_j ≥ 0, all γ_k > 0" in place of "Signs (+)". Or on P941: "(the proof of Theorem 5′ uses only β_j ≥ 0, γ_k > 0)".

**8.6 How my Lemma J′ relates to Lemma J (question 3).** Lemma J is the stronger, more general lemma; my J′ is a special case of it, and it is exactly the case that the claim in Theorem 5 uses. Under the hypotheses of J′ (three descending members, position (M1) or (M1\*), c_k < c_k3 < c_k2 in P924's names, b_j2 ≥ c_k3·t) the hypotheses of J hold: "T2 before T1" (my proof, first lines), β_j > β_j2 (my step 1), (b) and (a) as in 8.3. The only difference in the hypotheses: I get b_j < b_j2 from c_k < c_k3 (the C-corner of T3 lies above that of T1, which Corollary 2 of P941 gives anyway), P924 gets it from c_k·t ≤ b_j2 (T1 good). My proof (two relations between five rays each, part 3) is longer and gives nothing more; P924's proof is the better one. My count in part 3 (rise from the previous member of the B-corner) and P924's count (good members and the next good member of the B-corner) are the same idea and give the same bound. So Lemma J, Theorem 5 and Theorem 5′ have now been derived twice by me in two ways, and tested (8.2 and part 5).

**8.7 Effect on the verdicts of part 1.** Item e: Theorem 5 applies as P941 says: CORRECT. Item f: CORRECT AFTER REPAIR (the one word of 8.5). Item g: Lemma J CORRECT, Theorem 5 CORRECT, Theorem 5′ CORRECT (with the remark that it holds for β ≥ 0).
