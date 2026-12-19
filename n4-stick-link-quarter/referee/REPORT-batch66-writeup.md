# Batch 66 write-up review: Addendum 43 (n4-stick-link-quarter), draft of 2026-12-19

Referee: independent, cloud container only. The draft was not edited. Nothing was pushed, posted, emailed or sent.
Inputs: `/home/claude/a43/n4-stick-link-quarter/` (README.md, code, logs, referee/), the published repository cloned read-only to
`/home/claude/a43/repo`, Fable's reply `/home/claude/review65/in/P568-reply.md`, and the brief `P568-brief-round6.md` (to see where "R" comes from).

## Verdict: CONFIRMED WITH FIXES

The mathematics in Lemmas 43.2, 43.3, 43.4 and 43.6, Theorems 43.1 and 43.5, Corollary 43.1a, the consequences paragraph and §4 is
correct as written. I rederived every sign and orientation and all of them agree with batch 65's fixes m1–m4, M1 and M2. The check
script reproduces its log byte for byte. The checksums are valid, the file list is complete, and nothing sensitive is in the folder.
Nothing in the draft says that (B) or 1/8 is proved; §3 and §4 say clearly that they remain open.

There are four moderate fixes:
- the title drops "in ℝ³";
- the smooth-identity sentence in §6 has the geometry wrong (the tangent rays sweep the *other* two sectors, not the double wedge);
- "Addendum 25's rate conjecture R" misattributes R and never defines it;
- "Every Addendum-41/42 bound was proved on S³" is false (Theorem 42.1 is an ℝ³ theorem).

The other fixes are minor.

## Fixes, ranked by severity

### Moderate

**1. The title overclaims.** On S³, (B) is open, so "Two polygons link at most mn/4 times" reads as more than is proved.
Replace line 1 with:
> # Two polygons in ℝ³ link at most mn/4 times: the double-wedge identity, its spherical version, and what it leaves open (2026-12-19)

**2. The smooth identity: the wrong sectors (§6, first bullet, last sentence; also the litcheck's item 2).** At b_j the forward
tangent rays turn from the direction −u = b_j − b_{j−1} to v. They sweep the sector spanned by −u and v, and the backward rays sweep
the sector spanned by u and −v. These are the two sectors *complementary* to W_j (Fable says this correctly: "The complement of W_j in
P_j is swept by the tangent lines at the corner"). The identity in the double-wedge form then follows because A meets each whole
plane P_j with algebraic intersection 0, so counting A against the complementary sectors gives −Σ_j I(A, W_j). The sentence "for a
polygon the forward and backward tangent rays sweep exactly the double wedges at the vertices" is wrong. The error comes from
REPORT-litcheck-P574.md, item 2 ("S⁺ = Σ_j (sector at b_j) … which gives Σ_j W_j"). Batch 65 marked the "smooth meaning" UNCHECKED.
Replace the sentence with:
> Lemma 43.3 is the polygonal form of that formula. For a polygon the tangent rays along an edge stay on the edge's line, and at the
> vertex b_j the forward and backward tangent rays sweep the two sectors of P_j complementary to W_j (spanned by −u, v and by u, −v).
> Since A meets each plane P_j with algebraic intersection 0, the signed count of A against those sectors is −Σ_j I(A, W_j), which
> gives the double-wedge form.

Also add to the §8 row for `referee/REPORT-litcheck-P574.md`: "its item 2 names the wrong sectors; see §6".

**3. Conjecture R is misattributed and undefined (§2, last paragraph; §4).** Addendum 25, §5 conjectures ⌊n/2⌋⌊m/2⌋ − [both even],
which Corollary 42.4 refutes. No published addendum states or names "R". R is ½·min(⌊L/2⌋n, L⌊n/2⌋) − [L, n both even]. Fable proposed
it in round 4; it appears in our round-6 brief and in the batch-62 report only. The two formulas agree when both are even, which is why
the "−1" is a fair thing to mention. Replace "What it does not give … The first open even pairs are (8,8) and (6,12)." with:
> What it does not give is the "−1 when both are even" of conjecture R, |lk| ≤ ½·min(⌊L/2⌋n, L⌊n/2⌋) − [L and n both even], which
> Fable proposed in an earlier round (unpublished; for L, n both even it coincides with the formula conjectured in Addendum 25, §5,
> which fails for odd sizes, Corollary 42.4). In ℝ³ the −1 is published for L = 4 with every even n (Theorem 42.1) and for L = 6 with
> even n ≤ 10 (Theorem 25.7). The first open even pairs are (8,8) and (6,12).

In §4, replace "(\*) with the bound ½n⌊L/2⌋ is conjecture R for A in a hemisphere." with "(\*) with the bound ½n⌊L/2⌋ is the A-side
half of conjecture R (§2), without its −1, for A in a hemisphere."

**4. The scope sentence of the comparison (§2) is false.** Theorem 42.1 is stated and proved for polygons in ℝ³ only, and Proposition
42.3 is also an ℝ³ result. Replace "Every Addendum-41/42 bound was proved on S³." with:
> The published bounds of Addenda 25, 26, 41 and 42 are S³ results, except Theorem 42.1 (a quadrilateral, ℝ³ only).

### Minor

**5. The sharper form needs general position (Theorem 43.1).** The bound |lk| ≤ ¼·#{(i,j) …} is not invariant under perturbation, and
P_j is undefined if three consecutive vertices are collinear. So "general position costs nothing" (§1) does not cover it. Replace
"and, more sharply," with "and, if A and B are in general position (§1), more sharply,".

**6. Proposition 43.7 has no proof in the text.** It is labelled as a proposition, but the README gives only "checked by hand".
Batch 65 supplied a derivation and recommended PROVED. Add this after the display:
> *Proof* (batch 65). In general position (no vertex of B on ∂H, no three consecutive vertices of B̂ collinear, A missing every chart
> line used): a disc for A lies in H, and arcs of B in −H do not meet it. In the chart, an interior run of B ∩ H is part of B̂, and the
> wedges at its interior vertices give 2f on each of its edges, as in Lemma 43.2. At a run end b_j (j ∈ V₊), ½∂W_j(B̂) restricted to the
> line of the Ext edge e equals the actual ray of B ∩ H on that line plus ½ times the whole line, oriented from b̂_j to b̂_{j+1}.
> Summing, and intersecting with the disc of A, gives the formula. ∎

Also add "(general position as above)" to the hypotheses.

**7. Montesinos–Nuño are paraphrased without the sign (§6, first bullet).** Their Prop. 2.7 weights each intersection by sgn(λ)
(P574, item 1). Replace "2·lk(α,β) is the signed intersection of β with the ruled surface α + λμ" with:
> 2·lk(α,β) = Σ sgn(λ_i)·ε_i over the points α(t_i) + λ_iμ(t_i) at which β meets the ruled surface α + λμ (ε_i the local intersection
> sign)

Replace "With μ = α′, 2·lk is the signed number of tangent lines of α that meet β." with:
> With μ = α′, 2·lk is the signed number of tangent lines of α that meet β, forward and backward half-lines counting with opposite
> signs.

**8. The comparison list and sharpness (§2, Corollary 43.1a).** I checked every entry against ½·min(⌊L/2⌋n, L⌊n/2⌋):
- The triangle, hexagon, octagon and (9,9) entries are correct.
- The heptagon entry is correct as an upper bound; the exact value at n = 3 is 3, not 4.
- The pentagon value n holds for n ≥ 4 only (it is 2 at n = 3), as batch 65's m1 said.
- In the quadrilateral entry, "there" is ambiguous.
- The octagon 2n − 2 for odd n is also new in ℝ³ for odd n ≥ 7: Theorem 26.4(a) gives 2n, and the sign-pattern values 4 and 8 of
  Addendum 25 cover only n = 3 and 5.

The bound is attained in more cases than listed. I checked these exactly with `code/check_identities.py`'s functions on the A42 data:
- every pentagon example with n = 6 and 8, …, 13 has |lk| = n, every column 2, and crossings = 4|lk|;
- the quadrilateral examples with odd n = 3, 5, 7, 9 have |lk| = n − 1, which equals the bound;
- the n = 3 example is itself a triangle–quadrilateral pair with |lk| = 2.

Replacements:
- "pentagon n;" becomes "pentagon n (n ≥ 4);"
- "quadrilateral n − 1 for odd n and n for even n, weaker than Theorem 42.1's n − 1 there;" becomes "quadrilateral n − 1 for odd n
  (equal to Theorem 42.1, and attained) and n for even n (Theorem 42.1 gives n − 1);"
- "octagon 2n − 2 for odd n and 2n for even n;" becomes "octagon 2n − 2 for odd n (new in ℝ³ for odd n ≥ 7) and 2n for even n;"
- Corollary 43.1a, second sentence:
> The bound ½·min(⌊m/2⌋n, m⌊n/2⌋) is attained for (3,4) (T(2,4) from a triangle and a quadrilateral: Naimi–Pavelescu, as reported by
> Flapan–Kozai; also the n = 3 entry of `n4-small-polygon-linking/data/quadrilateral_examples.json`), for (4,n) with every odd n
> (Theorem 42.1), and for (5,n) with n = 6, 8, …, 13 (`data/pentagon_family.json`; and the (5,9) pair `data/pentagon_9gon.json`, in
> which every column is 2 and the crossing count is 36 = 4·lk).

Side note for the main session, not part of this draft: A42, §3 says "The values at n = 6, 7 are only the best found". At n = 6 the
value 6 equals the upper bound n of Theorem 26.4(b), so the maximum is exact there too. This could go into the A42 pointer note.

**9. Lemma 43.2's wording.** The ∂W_j are 1-chains. Replace "As locally finite 2-chains, Σ_j ∂W_j = 2B." with "As locally finite
(Borel–Moore) 1-chains, Σ_j ∂W_j = 2B."

**10. The push-off data are neither shipped nor reviewed (§3, "Shared vertices").** Batch 65 quoted them from us and did not
recompute them. "Links c about as much as −c does" is also vague. Replace the lead-in with:
> For the record torus polygons Γ, every push-off Γ_ε we tried has lk(Γ, Γ_ε) of the same sign as lk(Γ, −Γ), so Theorem 43.5 gives
> nothing there (our own runs, P573; not included here and not reviewed):

Keep the four bullets.

**11. The antipodally symmetric A (§3, M2).** Under (B)'s general position no A = c is exactly symmetric, because no two of the points
are antipodal. But every small perturbation of a symmetric A keeps lk(A,aB) = lk(A,B), so the obstruction still holds. Append:
> Such A are excluded by the general position of (B), but every small perturbation of one has the same property, so the obstruction
> is real.

**12. Attribution and reviews (header, §7).**
- Line 8 lists "Lemmas 43.2–43.4" and omits 43.6. Change it to "Lemmas 43.2–43.4 and 43.6".
- In the §7 table, add m4 ("the both-even −1 partly published") to the applied fixes.
- Add a name map, as A41 does: "The reports use Fable's names: Lemma 1 = Lemma 43.2, Lemma 2 = Lemma 43.4, Theorem A = Theorem 43.1
  (with the identity, Lemma 43.3), Lemma 1′ = Lemma 43.6, Theorem B = Theorem 43.5, the hemisphere formula = Proposition 43.7."

**13. The Banchoff description (§6).** I could not read Banchoff, so I can only check the text against the main session's summary.
"Crossing signs of edge pairs" and "a decomposition by dihedral angles" are interpretations that the summary does not contain.
Replace the first sub-bullet with:
> His Theorem 3 writes lk(X, Y) of two polygons as Σ c_ij + Σ w_ij, where w_ij is the winding number of the quadrilateral
> X_{i−1}Y_{j−1}X_{i+1}Y_{j+1} about the line X_iY_j; the terms are indexed by pairs of vertices, not by the vertex planes of one
> polygon.

Replace the second sub-bullet with:
> His §4 expresses the *self*-linking of one polygon as the algebraic number of forward or backward cross-tangents (or cross-normals,
> cross-binormals), citing Pohl's Theorems 7–8. This is the closest statement we found: a one-polygon analogue of Lemma 43.3.

The main session should confirm what Banchoff's c_ij are before printing any description of them.

**14. §8: the referee scripts do not all run as shipped.**
- Every script does `from geom import *`, so it must be run from `referee/scripts/` with plain `python3`. Under `python3 -I` all of them
  fail with ModuleNotFoundError.
- `t1b_examples.py` reads `/home/claude/review65/repo/n4-small-polygon-linking/data/`. Its first two parts reproduce the report (the
  (5,9) pair and the quadrilaterals n = 3..10). Its pentagon_family part then crashes (`sorted(d, key=int)` hits the key 'A').
- `t3_hept.py` reads an absolute `/home/claude/review65/repo/...` path. It runs here and reproduces lk(A,aB) = 0 and Λ = 6, 9, 12.

Replace the end of the scripts row with:
> … The referee's working paths are kept: run them from `referee/scripts/` with `python3` (not `-I`; they import `geom.py`);
> `t1b_examples.py` and `t3_hept.py` read the repository from `/home/claude/review65/repo/`, and `t1b_examples.py` stops with an error
> at its last part (the pentagon family), after printing the results quoted in the report.

**15. Code (optional).** T1 and T2 assert |w| = 2|lk| and record the sign set. Asserting `w == 2*l` (T1) and `w == 2*lam` (T2)
directly would make "global sign +1" part of the pass condition; the printed sign set {1} already shows it. T3 could also loop over
`pentagon_family.json`, since item 8 adds those cases.

**16. Numbering (optional, cosmetic).** Theorem 43.1 is stated after Lemmas 43.2–43.4, and "Corollary 43.1a" is a new style for the
repository. I would leave this alone to keep the numbers consistent with the referee report, but renumbering is possible.

## What was checked

**1. Mathematics, line by line.**
- *Lemma 43.2.* The rotation by π preserves the orientation of P_j. The direction table −,+,+ / +,+,− sums to 0,2,0. Convexity of S₁
  follows from non-collinearity.
- *Lemma 43.3.* The boundary argument is correct (D compact, W_j closed, A missing every ℓ_j). For the explicit c_ij, orienting P_j by
  (v,u) makes ∂S₁ run in along u and out along v. I(curve, surface) = I(surface, curve) in ℝ³, so sgn det(v, u, d) is consistent.
- *Lemma 43.4.* The alternation argument is correct, and k_j/2 ≤ ⌊L/2⌋.
- *Theorem 43.1.* The symmetric form and the refinement are correct (the refinement with fix 5).
- *Lemma 43.6.* I recomputed the arcs. R₂ = f_j + β and R₂′ = a(f_j) + α (from −b_j to b_j). ∂S₃ = −R₁′ − R₂′ agrees with
  S₃ = −a(S₁), because a reverses orientation on a 2-sphere. The halves give ½(f + β − af − α) + ½(α + f − β − af) = f − af. The m2
  fix is right.
- *Theorem 43.5.* Correct. The symmetric form uses lk(B,aA) = lk(aB,A) (a preserves orientation on S³, and lk is symmetric on S³).
- *Consequences.* With A = c and B = −c′, aB = c′, and vertex-disjoint c, c′ are disjoint under A41's general position. If c and −c′
  lie in H, then c′ ⊂ −H and lk(c,c′) = 0. The diagonal terms lk(c,−c) = 2·deg hold, and the record values 6, 12, 20, 30 equal
  2·C(m,2).
- *§4.* The max identity is correct. The termwise bound ¾n⌊L/2⌋ holds (|w_e| ≤ ⌊L/2⌋, |V₊| + |Ext| ≤ 3n/2). I rederived the invariant:
  the chain at vertex j has coefficients (x, x, y, y) on (f, β, af, α), and the chain at j+1 has f = α and β = af, so
  coef(f) + coef(af) = coef(α) + coef(β) always. B − aB passes the test; B and B + aB fail it. The heptagon values 6, 9, 12 equal
  ½·min(3m, 7⌊m/2⌋) at m = 4, 6, 8.
- *Overclaims.* (B) and 1/8 are not claimed. On novelty the wording is careful ("not found", "not exhaustive", "MathSciNet and zbMATH
  not searched"). The one overclaim is the title (fix 1).

**2. Code.** `cd code && python3 -I check_identities.py ../../../a42/n4-small-polygon-linking/data` and the same command with the
cloned repository's data both give output identical to `logs/check_identities.log` (7 s). I ran these referee scripts in a scratch
copy:

| Script | Result |
|---|---|
| t1_identities | 3,022 tests, 1,193 with lk ≠ 0, 0 mismatches, sign {1}, 0 violations |
| t1c_walks | 1,371 tests, 0 mismatches, 0 violations |
| t2_S3 | 2,895 tests, 0 mismatches, 991 with lk(A,aB) ≠ 0, 239 with the same strict sign, 300/300 symmetric; lift consistency 397/397 |
| t5_hemi | 2,299/2,299 matches; the "+" variant matches 1,702, i.e. 597 failures |
| t6_zarc | lk = 4, X = (−2, 2, 2, −2), w = −2, −2 |
| t3_hept | as in the report |
| t1b_examples | partial, as in fix 14 |

All of these match README §5 and the batch-65 report.

**3. Cross-references.** Every cited result exists and says what the draft claims:
- Prop 41.2: an n-gon and a quadrilateral with lk = n − 2, in ℝ³.
- Prop 41.3: the diagonal terms are 2·deg.
- Cor 41.8: 3LL′/8.
- Prop 41.9: 31/98 for L, L′ ≥ 8, with the ℝ³ reading in A41 §5.
- Thm 42.1: a quadrilateral, n − 1, ℝ³.
- Cor 42.6: the smallest open pair is (9,9).
- Thm 25.7: a hexagon, ⌊3m/2⌋ − 1 for 3 ≤ m ≤ 11.
- Thm 26.4: a pentagon m, an octagon 2m.
- `n4-linking-bounds/referee/c6_break_n7_planar.json` exists.

The exceptions are fixes 3 and 4. The §6 literature entries agree with P574, except the sector sentence (fix 2) and the missing sgn λ
(fix 7). Negami (Trans. AMS 324, 1991) and Adams et al. (JKTR 6, 1997) are on P574's "must include" list; adding them to §6 is
optional.

**4. Files.** `sha256sum -c SHA256SUMS` gives all 17 OK, and every file is listed. A search for keys, tokens, e-mail addresses and
personal or home paths found nothing. The only paths are the referee's `/home/claude/review65/...` working paths. §8 is accurate
except for fix 14.

## Suggested pointer texts

**Top-level README, new paragraph (above the forty-second):**
> **New (2026-12-19, forty-third addendum): two polygons in ℝ³ link at most mn/4 times.** For disjoint polygons in ℝ³ with L and n
> edges, twice the linking number is the signed count of crossings of one polygon with the "double wedges" at the vertices of the
> other (the polygonal form of a tangent-line formula of Pohl and Montesinos–Nuño). Hence |lk| ≤ ½·min(⌊L/2⌋n, L⌊n/2⌋) ≤ Ln/4, and
> every two-component stick link with m and n sticks has |lk| ≤ mn/4; the 1/4 cannot be lowered (the literature we found has only
> mn/2, and Hsu 2014 names mn/4 as a goal). On S³ the same bound holds for lk(A,B) − lk(A,−B). That gives the two-polygon bound (B)
> in some cases, but not in general: (B), and with it the constant 1/8, remain open, and (9,9) is still the smallest open pair on S³.
> Cold-reviewed, literature-checked, write-up reviewed. See [n4-stick-link-quarter/](n4-stick-link-quarter/README.md).

**Addendum 41.** Put this note at the end of the "Stick links in ℝ³" paragraph of §5, after the display, and point summary item 4 to
it:
> *(Note, 2026-12-19: in ℝ³ this is superseded by Theorem 43.1 of the forty-third addendum, |lk(c, d)| ≤ ½·min(⌊m/2⌋n, m⌊n/2⌋) ≤ mn/4
> ([n4-stick-link-quarter/](../n4-stick-link-quarter/README.md)), which also settles the one-hemisphere case of (B) mentioned in §3. On
> S³, Corollary 41.8 and Proposition 41.9 remain the best general bounds we have.)*

Optionally, at the end of §3 ("that case is an open goal in the literature (Hsu 2014, §5)"): "*(Proved in the forty-third
addendum.)*"

**Addendum 42.** Put this at Corollary 42.6, after "The smallest open pair is (9, 9).", and the same in the summary paragraph:
> *(Note, 2026-12-19: this refers to (B) on S³. For polygons in ℝ³, i.e. c and −c′ in one open hemisphere, every pair, (9,9)
> included, is settled by Theorem 43.1 of the forty-third addendum ([n4-stick-link-quarter/](../n4-stick-link-quarter/README.md)),
> |lk| ≤ ½·min(⌊L/2⌋n, L⌊n/2⌋); in particular two 9-gons in ℝ³ link at most 18 times.)*

And in §3, "Not claimed", after "whether odd polygons with m ≥ 7 sides can link more than ⌊m/2⌋/2 per edge of the other polygon":
> *(answered in ℝ³, negatively, by Theorem 43.1 of the forty-third addendum)*

Optional: in §6, after "and after that result asks for the analogous bound for n-gons with n ≥ 4": "*(Theorem 43.1 of the
forty-third addendum gives ½·min(⌊m/2⌋n, m⌊n/2⌋) for every m.)*"
