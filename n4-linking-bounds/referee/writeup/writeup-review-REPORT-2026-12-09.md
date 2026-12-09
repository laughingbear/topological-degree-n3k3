# Write-up review — `n4-linking-bounds/README.md` (twenty-fifth addendum), package `n4-linking-bounds-writeup-review-2026-12-09.zip`

Referee: Claude (Fable 5.1), fresh session, 2026-12-09, cloud container (2 cores). Scope: the write-up — is every sentence of README.md
true, supported by a shipped artifact or a cited review, and not overstated. Everything below was recomputed with my own code
(`referee/writeup/` in the returned zip) or by re-running the shipped scripts from a clean unpack, as the prompt asks. All 42 SHA256 sums
verify.

## Verdict

**CONFIRMED WITH FIXES.** No statement is refuted; every number in the README that a shipped artifact supports reproduces. The fixes
are to wording and scope: one overstatement in the summary paragraph (exact maximum claimed for m ≤ 11, proved only for m ≤ 8), one
claim whose cited file does not contain what is claimed (c = 5, 6 of the sharp triangle examples — true, and in a shipped script, but
not in the cited JSON), one wrong count ("three projections" — the shipped code and log have two), one step of a proof described as a
numerical check although it is a proof, one "exactly" that the earlier review explicitly left open, and a review-scope sentence that is
too broad. One new literature item (a 2010 dissertation conjecture that the shipped witnesses contradict) should be added before
publication. Two of the README's statements can be strengthened at no cost from shipped artifacts (exact octagon maxima for m = 3..6;
the link types of two of the section-6 examples).

| Statement | Verdict | One line |
|---|---|---|
| Title, one-paragraph summary | CONFIRMED WITH FIXES | "determine the exact maximum … 3 ≤ m ≤ 11" overstates Theorem 25.7 (exact only for m ≤ 8) |
| Header (review scope) | CONFIRMED WITH FIXES | "Everything in sections 1–5 was checked" — the second encoder of 25.7 (p320) was not in the cold review |
| Lemma 25.1 | CONFIRMED | statement, sign and proof exactly as confirmed (C1), both wording fixes applied ("substitute J", no "disc") |
| Lemma 25.2 | CONFIRMED WITH FIXES | "exactly those T" → "every T whose 6-set carries all its relations" (the reviewer: sufficient, not shown necessary); no proof line for real vectors; header should say the sign-map form is exhaustive enumeration |
| Lemma 25.3 | CONFIRMED WITH FIXES | identity and |ℓ| ≤ n/2 as confirmed (C3); "attained for c = 2..6 (referee/sharp_triangle_examples.json)": the file has c = 2, 3, 4 only; c = 5, 6 come from `sharp()` in `referee/scripts/c4_check.py` (I re-ran it and recounted all five with own code) |
| Theorem 25.4 | CONFIRMED | hypotheses are the reviewer's corrected ones (C4 fix 1); proof line by line correct; one implicit step worth a clause (any 2-chain bounded by A gives the same lk) |
| Flat model (§3) | CONFIRMED WITH FIXES | correctly a limit statement with ±D; "at the point where its arc crosses the sphere" should say −x (antipode of the crossing of J → K); the bound j⌈k/2⌉ + ⌊k/2⌋ needs "|D| ≤ j", which is true but unstated; p318 header and check are consistent with the reviewer's sign fix (SVD frame det = −1 verified) but hard-code that frame |
| Proposition 25.5 | CONFIRMED | identical to the reviewer's precise statement (C5), lk(A, −B) explicit, orientation convention stated |
| Theorem 25.6 | CONFIRMED WITH FIXES | statement = reviewer's corrected statement (C6 fix); chain description agrees with `c6_chain_own.py` in every detail; all numbers reproduced; step (ii) is a proof but is written as a "check" |
| Theorem 25.7 | CONFIRMED WITH FIXES | all SAT values reproduced by the shipped encoder (m = 3..11), the reviewer's (m = 3..9) and my own third encoder (m = 3..6); R³ and S³ witnesses recounted; proof should say how general position and the sign are removed; "fan count by us" has no shipped artifact |
| §5 conjecture | CONFIRMED | every listed value fits ⌊n/2⌋⌊m/2⌋ − [both even]; should say the §3 values are search maxima (lower bounds) |
| §6 link types | CONFIRMED WITH FIXES | polynomials reproduced by an independent method (region matrix, 3 projections each); Δ/(t−1) at 1 = lk; not T(2,2lk), and for m = 5 not T(4,6) either; "three projections" → two; exteriors identified as L6a2 (m = 3) and L11n253 (m = 4) by SnapPy's census |
| §6 rung-3 witnesses | CONFIRMED | all five patterns and totals reproduce; "close to one great 2-sphere, columns alternate" holds (numbers below) |
| §6 uniform-law arithmetic | CONFIRMED | mn/4 and 2m correct; "for j = 3 up to k = 9" needs its citation (Addendum 24) |
| §7 literature | CONFIRMED WITH FIXES | Hsu's Props 4.1.1, 4.3.1 and the "factor 1/2" goal verified at the source; Jin 1997 reference verified; Viro arXiv verified; Jin attribution should be made precise; add Karadayi 2010 (conjecture contradicted by the shipped witnesses); "do not claim novelty" is accurate and cautious |
| §8, §9 | CONFIRMED WITH FIXES | add non-claims (attainment for m = 9..11); files list: note the referee scripts' external paths; remove `__pycache__` |

## Numbers reproduced

Chain (`referee/scripts/c6_chain_own.py`, re-run, 25 s): 3,840 six-point GP sign maps; 3,486,720 seven-point extensions; 460,800 state
pairs; 1,843,200 chain entries with weights −2: 84, −1: 47,634, 0: 1,301,874, 1: 467,874, 2: 25,734; free-start maxima k = 1..12:
2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19 = ⌊(3k+2)/2⌋; fixed point after 6 sweeps, max O = 1, max E = 2 (units 2w − 3). All equal to the
README and the earlier report. `c6_real_vs_chain.py` (re-run): 300,000 real steps, 0 missing transitions, 0 real gain > chain weight,
0 potential violations; row-4 joint counts (−1,0) 9,372, (0,0) 253,382, (0,1) 28,005, (1,1) 9,241 — identical to the report.

Cyclic SAT. Shipped encoder `code/p320_cyclic_sat.py`, re-run from a clean unpack: hexagon m = 3..11, SAT at 3, 5, 6, 8, 9, 11, 12, 14, 15
and UNSAT one above (every case decided; m = 11: 83 s); octagon m = 3, 4, 5: SAT at 4, 7, 8, UNSAT at 5, 8, 9. Variable and clause counts
identical to `logs/p320_cyclic.log` (e.g. m = 11: 559,964 vars, 2,603,893 clauses). Reviewer's encoder `referee/scripts/c6_sat_cyclic.py`
(re-run): hexagon m = 3..9 → 3, 5, 6, 8, 9, 11, 12; octagon m = 3..5 → 4, 7, 8. My third encoder (`ref3_cyclic_z3.py`: z3, GP relations as
direct Boolean formulas, no auxiliary product variables, gain as an integer sum, no totalizer): hexagon m = 3..6 → 3/4, 5/6, 6/7, 8/9
(SAT/UNSAT); octagon m = 3, 4 → 4/5, 7/8; quadrilateral m = 3, 4 → 2/3, 3/4. Three encoders agree wherever they overlap.

Witness recounts, own code (`ref_lk_R3.py`, `ref_lk_S3.py`): `c6_break_R3_n6.json`, m = 3..8: |lk| = 3, 5, 6, 8, 9, 11 by five random
projections (crossing signs), by the fan of A and by the fan of B in R³; the stored S³ vectors are exactly the lift of the R³ pair with
B′ = −lift(B) (Gram matrices agree to 1e-15); join degree lk(A, −B′) = 3, 5, 6, 8, 9, 11 on S³ and the lifted pair gives −3, …, −11
(the README's "minus the classical linking number" with the right sign). `c6_break_n6.json` (S³), m = 3..8: join degree at random points
and the cyclic sink sum both 3, 5, 6, 8, 9, 11; min |det| over all 4-subsets 8.5e-4, 9.3e-6, 7.0e-4, 8.7e-5, 1.2e-3, 6.8e-4 (as stored).
Planar witnesses `c6_break_n{4..9}_planar.json`: A exactly planar (smallest singular value 0), all 36 values reproduce the table of the
report (n = 4: 2,3,4,5,6,7; n = 5: 2,4,4,6,6,8; n = 6: 3,5,6,8,9,11; n = 7: 3,6,6,9,9,12; n = 8: 4,7,8,11,12,15; n = 9: 4,8,8,12,12,16).
Sharp triangle examples: the JSON holds c = 2, 3, 4 (|lk| = 2, 3, 4 recounted three ways, all vertices in one open hemisphere); `sharp(c)`
of `c4_check.py` gives c = 2..6 with |lk| = 2, 3, 4, 5, 6, min |det| 3.0e-3, 4.5e-5, 1.0e-4, 1.2e-5, 4.4e-5 (the report's "between
1.2e-5 and 3.0e-3"), recounted with own code; `sharp_triangle_examples_c2to6.json` in my zip has all five.

Section 6. Alexander polynomials by my own method (Alexander's region matrix from my own diagram extraction, the corner rule validated
on 3_1, 4_1, 5_1, 5_2, 6_1, L2a1, L4a1, L6a3, L5a1 from spherogram's table): m = 3: (t−1)(2t²−t+2) [12, 9, 12 crossings], m = 4:
(t−1)(t²−t+1)(t²+3t+1) [23, 29, 23], m = 5: (t−1)(t⁴+1)(t⁶+t³+1) [27, 21, 25]; Δ/(t−1) at t = 1 = 3, 5, 6 = lk; components alone 1. All
equal to `logs/p321.log` (whose values I also reproduced byte-identically by re-running p321). None equals (t^{2lk} − 1)/(t + 1); for
m = 5, T(4,6) has (t−1)(t²+1)(t²−t+1)(t²+t+1)(t⁴−t²+1)², also different. SnapPy `exterior().identify()`: m = 3 → L6a2 (6²₂, m203),
m = 4 → L11n253 (t10604), m = 5 → not in the census. Rung-3 witnesses: all five patterns and totals (7, 7, 7, 6, 11) reproduce; min |det|
as stored (k5: 1.64e-4, no stored value); 200/200 perturbations at 1e-4 keep each pattern; base singular values (3 1 3 and k5)
[1.90, 1.56, 1.38, 0.24], [2.16, 1.51, 0.98, 0.32], [2.11, 1.45, 1.15, 0.34], [2.16, 1.40, 1.16, 0.18], base heights ≤ 0.19, column heights
alternate in sign in every example (the 3 3 example is less flat, 0.65, and the README does not claim it). p318: det of numpy's SVD frame
for the witness base = −1.0000, as the header says.

Clean-unpack runs: `p316_fan.py ident`, `p317_tetra_chi.py`, `p318_roundtrip_flat.py`, `p319_cyclic_linking.py`, `p321_linktype.py 3 4 5`
reproduce their logs byte-identically (7 s, 2 s, 2 s, 3 s, 11 s); p320 reproduces every verdict and every variable/clause count (timings
differ). Needs: numpy; python-sat (p320); sympy (p321) — as the README says.

## 1. Statement-by-statement audit

- **Setting / general position.** "Every four of the vectors that occur in it are independent" — as in the review. Theorem 25.4 does not
  invoke it (its own hypotheses are the reviewer's), Prop. 25.5 and Lemma 25.3 do, 25.6 and 25.7 are stated without it (as fixed in
  C6), and 25.6 (iv) removes it. Consistent.
- **Lemma 25.1.** Statement (sink ⇔ arc −J → −K pierces (A₀, A_i, A_{i+1}); g = sign det(A₀, A_i, A_{i+1}, −K)) equals C1 including the
  sign (−sign det(A₀, A_i, A_{i+1}, K)). Proof: Cramer ⇒ coefficients of A₀ negative ⇒ the positive relation ⇒ cones meet; the sign
  by substituting J: det(A_i, A_{i+1}, J, K) = −(1/c)·det(A₀, A_i, A_{i+1}, K) — correct, and the reviewer's "substitute J" is applied.
  "F is a disc" is gone; F_A is "the cone over A from A₀, i.e. the 2-chain". Every step justified.
- **Lemma 25.2.** Statement = C2. Not justified in the text: no proof at all for real vectors (the exhaustive sign-map enumeration does
  cover real vectors, since every real 6-set gives one of the 3,840 maps, but the README does not say so; a one-line topological proof
  exists). "Available for exactly those T whose 6-set carries all its relations": the earlier review wrote "exactly those … because every
  sign the lemma uses lies in that 6-set" and then "(dropping any single one of the 15 relations still leaves the lemma true, so the
  condition is sufficient, not shown minimal)". "Exactly" is therefore not confirmed. Fix F3.
- **Lemma 25.3.** Identity and |ℓ| ≤ n/2 (= j + 1) as in C3, proof as checked there (one crossing per edge, alternation). The
  symmetry lk(A, C) = lk(C, A) used in "equals that of A with the triangle" is standard for S³ and was verified numerically with signs
  by the reviewer. The attainment sentence cites a file that holds only c = 2, 3, 4. Fix F4.
- **Theorem 25.4.** Hypotheses are exactly the reviewer's corrected statement ("consecutive vertices not antipodal" is in the definition
  of polygon). Proof correct line by line (D up to a constant, 2c ≤ m crossings, pairing, ⌊n/2⌋ one way, small move). Implicit: that lk
  defined with F_A equals the intersection number with a chain on S — true since the two chains differ by a 2-cycle, a boundary in S³.
  The hypothesis "no vertex of B on S" is removable by the same small move (Fix F5, optional).
- **Proposition 25.5.** Word for word the reviewer's precise statement; "(A, −B), not (A, B)" is explicit; the orientation and
  "minus the classical linking number" are in §1 and I confirmed the sign on the R³ witnesses (R³ crossing count +3, S³ join degree −3).
- **Theorem 25.6.** Statement = C6 fix. Proof: see item 2.
- **Theorem 25.7.** Statement = the reviewer's bold statement (m = 3..11 bound, attained m = 3..8, also in R³), now with two encoders
  as the reviewer asked. See item 3.

## 2. Theorem 25.6, steps (i)–(iv) against `c6_chain_own.py`

(i) States: the 3,840 GP sign maps on {0,1,2,3,4,J} × a free bit β_J — the script's `states` (3,840) and the index 2s + [β = −]. Steps: GP
sign maps on {0,…,4,J,K} (the script checks the seven 6-point restrictions, which is equivalent). Weight: exact signed sinks of rows
1–3 (`jkpos`/`jkneg` with the state bits) plus 1 iff χ(0,4,J,K) = +, β_J = +, β_K = − (`M[bj::2, bk::2]` with bj = 0, bk = 1 adds 1 to
the c04 = 1 slice); negative row-4 sink counted 0. "3,840 × 2 states and 1,843,200 transitions" — printed by the script. "O ≤ 1, E ≤ 2 in
units 2w − 3, fixed point" — printed (6 sweeps); the register recursion with E floored at 0 is the free-start one, so the fixed point
bounds every k-step path: Σ(2w − 3) ≤ 2 (k even) or ≤ 1 (k odd), i.e. Σw ≤ ⌊(3k+2)/2⌋. Correct. The README does not lean on anything
outside the folder for the proof; "This is the chain of Addendum 21" is a cross-reference only (the chain is defined in the text and
rebuilt in the folder).
(ii) As written, "(checked on 300,000 real steps)" suggests the domination is empirical. It is a proof: real determinant signs satisfy
every 3-term GP relation; rows 1–3 of the chain are exact sinks; a real positive row-4 sink has all five literals, hence the three; a
real negative row-4 sink is −1 ≤ 0. The reviewer says exactly this ("Does it bound an arbitrary real sequence? Yes."). Fix F7.
(iii), (iv) correct as checked in C6 (iii); the arithmetic r·lk ≤ (3rm + 2)/2 ⇒ lk ≤ 3m/2 + 1/r ⇒ lk ≤ ⌊3m/2⌋ is right.

## 3. Theorem 25.7

Encoder `p320_cyclic_sat.py`, read line by line: the GP relation for each (6-subset, 2-subset) is encoded through equivalence variables
e_i ↔ (χ(λab) = χ(λcd)) etc., with t₂ = −χ(λac)χ(λbd) positive iff ¬e₂, and the two clauses forbid "all three terms +" and "all three −"
— correct; all C(n+m, 6) × 15 relations are present. Sinks: P ↔ (g ∧ all four 0-substitutions negative), N ↔ (¬g ∧ all four positive) —
exact, two-sided. Columns: (n+q, n+(q+1) mod m) — cyclic; rows i = 1..n−2. Objective: Σ(P) + Σ(¬N) ≥ T + (number of cells) ⇔ gain ≥ T
— the totalizer bound is right. The reviewer's encoder is structurally different (16 forbidden assignments per relation, one-sided
sinks), mine is different again (z3). All agree.

Runs: see "Numbers reproduced". The README's wording is accurate: "two independent encoders", "every case decided" for m ≤ 11 is
supported by `logs/p320_cyclic.log` (m = 3..11 all SAT/UNSAT, no timeout) plus the report; the octagon m = 7 timeout is not claimed.

Attainment "for m = 3..8, also in R³": supported — `c6_break_n6.json` (S³) and `c6_break_R3_n6.json` (R³) recounted above. The proof's
"linking numbers recounted by three methods (join degree, fan count by the reviewer, fan count by us)": the first two are in the files
(`joindeg` at three points, `fan`); "fan count by us" has no artifact in `code/` or `logs/` (p321's crossing count covers m = 3, 4, 5
only). Fix F8 replaces it by what is shipped (and by my recount, if `referee/writeup/` is included).

The proof as written leaves two things unsaid that the theorem's statement ("disjoint", "|lk|") needs: the removal of general position
and the sign of lk — both are (iv) of 25.6. Fix F8.

Conjecture sentence: every value listed (hexagon m = 3..11; octagon m = 3..6; quadrilateral m = 3..10; planar table n = 4..9, m = 3..8)
equals ⌊n/2⌋⌊m/2⌋ − [both even] — checked. "Every value found" is honest, but the two kinds of value should be named: the SAT values are
maxima over GP sign maps (upper bounds for real pairs), the §3 values are search maxima (lower bounds). Fix F9. A free strengthening:
the octagon values 4, 7, 8, 11 (m = 3..6) and the quadrilateral values m − 1 (m = 3..8) are attained by the planar witnesses of §3
(`c6_break_n8_planar.json`, `c6_break_n4_planar.json`, recounted), so they are exact maxima, by the same argument as 25.7.

Values actually shipped, by how many encoders: hexagon m = 3..11 — p320 (log) + reviewer's encoder (report text; its script is shipped,
no log) [+ mine for m ≤ 6]; octagon m = 3..6 — p320 (log) + report [+ mine m = 3, 4]; octagon m = 7 — p320 SAT at 12 only, "≥ 13"
undecided, not claimed; quadrilateral m = 3..10 — report only, no log [+ mine m = 3, 4]; planar (n, m), n = 4..9, m = 3..8 — search
witnesses (files), not SAT.

## 4. Section 6

(a) `p321_linktype.py`, read line by line: projection by a random orthogonal Q onto (x, y), height z; crossings by a 2 × 2 solve with
strict 0 < s, u < 1; over = larger z; sign = sign of (over × under)_z — the right-handed convention; arcs from the sorted under-passages
(wrap-around arc 0); Wirtinger rows (1 − t, t, −1) at positive and (t − 1, 1, −t) at negative crossings (the Fox derivatives of
x_o x_i x_o⁻¹ x_k⁻¹ and x_o⁻¹ x_i x_o x_k⁻¹, the latter times t) — correct; last row and column deleted (any (n−1)-minor); degree < n so
n + 1 integer points suffice for the interpolation; `factor` — all correct. A component with no undercrossings returns 1 (fine here).
My independent computation agrees (above). "Not (2, 2·lk) torus links" is justified (different polynomials; the m = 3 polynomial is not even monic, which rules out every fibered
link, torus links included; for lk = 5 the only two-component torus link is T(2,10), for lk = 6 they are T(2,12) and T(4,6), all excluded). The README says "three projections each"; the shipped code runs seeds
(0, 1) and the log has two. Fix F10. The identification (L6a2, L11n253) is new information from this review; it is of the exteriors.
(b) See the numbers above: the sentence is true for the four examples it is made about. Fix F11 adds the numbers (optional).
(c) L_j(rm)/r → (j+1)m/2 = (n/2)(m/2) = mn/4 with n = 2j + 2; for j = 3, 2m — correct. L₂(k) = ⌊(3k+2)/2⌋ and L₃(2, 3, 5) = 6, 7, 11
agree with the formula j⌊(k+2)/2⌋ + ⌊(k−1)/2⌋. "For odd k this is the value L_j(k)" — correct (for even k the flat value is smaller by
j − 1). "for j = 3 up to k = 9": not checkable from the folder; cite Addendum 24 (Fix F12).

## 5. Flat model paragraph and p318

The paragraph is a limit statement ("as ε → 0") with the two hypotheses the reviewer named (base within ε of a great 2-sphere; columns
alternate sides) and avoids the sign by writing ±D — consistent with C4. Two gaps: (1) "±D at the point where its arc crosses the
sphere" — the gain is ±D(−x) where x is the crossing point of the arc J → K (equivalently D at the crossing point of −J → −K); (2) the
bound j⌈k/2⌉ + ⌊k/2⌋ needs |D| ≤ j for the fan from A₀ (true: D(−A₀) = 0, and the half great circle from −A₀ to y not through A₀ is
crossed only by the 2j edges not at A₀, alternately, so at most j one way) together with |D(y) − D(y′)| ≤ j + 1. Fix F6.
`p318_roundtrip_flat.py`: the header states the corrected rule gain(N→S) = −e·D(−x) with e = −det(b₁, b₂, b₃, ν) — this is the
reviewer's rule (det > 0 ⇒ e = −1 ⇒ +D) — and says the check is written for numpy's frame with det = −1; I verified det = −1.0000 for
this base. The check itself does not compute e, so it would silently fail on a numpy build whose SVD returns the other sign.
Suggested patch (one line): after `b3, nrm = Bq[:3], Bq[3]` add `e = -int(np.sign(np.linalg.det(Bq)))` and test
`key = (w_arc(Pf, J, K) + e * d, w_arc(Pf, K, J) - e * d)` with the print label "(gain(N->S) + e*D, gain(S->N) - e*D)". Log unchanged.

## 6. Literature

Verified at the source (Hsu's PDF through a reading tool): Prop. 4.1.1 "3 + 2n ≤ s(L) ≤ 3 + 2n + 1" for a triangle linked n times —
the README's "between 2n and 2n + 1 further sticks" is right; Prop. 4.3.1 "lk(L) < mn/2" — right; "the upper bound could be improved by
a factor of 1/2" is stated as a goal — right. Jin: Hsu attributes to Jin [4] a family of two-component links ("doubles" of the torus
knots T(p−1, p)) with s = 2 + 2√(1 + 4·lk); he does not write "mn/4". The README's "cited there for examples with lk close to mn/4" is a
gloss; with m = n = 2p sticks the formula gives lk = p(p − 1) = mn/4 − m/2 (the earlier report's reading). Fix F13 makes this precise.
Jin 1997: J. Knot Theory Ramifications 6 (1997), no. 2, 281–289 — verified. Viro: arXiv:math/0405364, "Linking number in a projective
space as the degree of a map" (linking number in RP³ as half the degree of a map from a 3-dimensional configuration space to RP³) —
"spherical form of a known formula" is a fair description; F13 words it as "S³ analogue".

Search for prior proofs (web, arXiv, X): nothing proves Theorem 25.4, Theorem 25.6 or lk ≤ mn/4. Two items should be added to §7:
- E. Karadayi, *Topics in Random Knots and R-matrices from Frobenius Algebras*, dissertation, Univ. of South Florida, 2010, §3.4:
  M_n = max |lk| over two-component links with n sticks per component; Lemma 3.4.5 M₃ = 1, M₄ ≥ 2; Conjecture 3.4.11
  ⌊n/2⌋ ≤ M_n ≤ ⌊n/2⌋ + 2, from sampling up to n = 30 (sampled maxima 1, 2, 3, 3, 4, 5, …). The shipped two hexagons in R³ with |lk| = 8
  exceed the conjectured 5. (Read through a reading tool; check the exact wording at the source before quoting.)
- C. Adams et al., *Stick index of knots and links in the cubic lattice*, JKTR 21 (2012), Prop. 6.2 (4n + 4 sticks for a lattice link with
  a planar component) — the nearest published relative of Theorem 25.4; it was in the earlier report and dropped from the README.
The README's "we found no source … do not claim novelty" is accurate and cautious enough; with Karadayi added it should say that one
prior conjecture is contradicted. Trivial bounds: 3(m − 2) (fan of B, each triangle links a hexagon at most ⌊6/2⌋ = 3 times by 25.3/25.4)
and 2m (a hexagon column gains at most j = 2, since rows r and r + 1 are never both + sinks) are right, and so is the comparison
(weaker at m = 3, equal at m = 4, new from m = 5).

## 7. Package hygiene

SHA256SUMS: 42/42 OK. Dependencies as stated. All six scripts run from a clean unpack inside `code/`; logs reproduce (see above).
Mentioned but not in the folder: `../n4-window-law/`, `../n4-window-ladder/`, Addenda 21–24 (repository-level, expected); nothing
else. Dead references inside `referee/`: the report refers to `CLAIMS.md`, `p247_chain.py`, `p295_registers.py`, `p296_lib.py`,
`p229_edge_king.py` (its review package, not shipped); `c4_check.py` hard-codes `/home/claude/pkg/linking-review-2026-12-09`, `c7_check.py`
and `c8_check.py` default to it and read `code/p316_realised_configs.json` (here `witnesses/…`); `c6_real_vs_chain.py` reads
`/tmp/own_chain_M.npy` and `/tmp/own_chain_reg.npz` written by `c6_chain_own.py`; `c6_chain_own.py` has an invalid escape `\{` in a
docstring (SyntaxWarning). Should not be published: `code/__pycache__/p316_fan.cpython-310.pyc` (a binary leftover, listed in
SHA256SUMS). Harmless: `import zipfile` unused in p321; "Bear's PC" in p316's header. `referee/sharp_triangle_examples.json` lacks the
c = 5, 6 entries the README cites it for (file `sharp_triangle_examples_c2to6.json` in my zip has all five, generated from the
reviewer's own `sharp()`).

## 8. Anything else

- Summary paragraph: "determine the exact maximum for a hexagon and an m-gon, 3 ≤ m ≤ 11: it is ⌊3m/2⌋ − 1" is the one real
  overstatement; Theorem 25.7 itself is stated correctly. Fix F1.
- Header: "Everything in sections 1–5 was checked in an independent cold review" — the second encoder (p320) was added after the
  review (the prompt calls 25.7 "NEW since the earlier review"), as were the "both encoders" claims for the octagon. Fix F2.
- Header: "Theorems 25.6 and 25.7 are computer-assisted" — so is Lemma 25.2's sign-map form (3,840 maps). Fix F2.
- §5, last paragraph: fine as a conjecture; see F9.
- §8 "Not claimed": add attainment for m = 9, 10, 11. Fix F14.
- Title: accurate.

## Fixes (exact replacement text; all are built into the returned `README.md`)

F1 (summary). "and determine the exact maximum for a hexagon and an m-gon, 3 ≤ m ≤ 11: it is ⌊3m/2⌋ − 1 (Theorem 25.7)." →
"and for a hexagon and an m-gon prove |lk| ≤ ⌊3m/2⌋ − 1 for 3 ≤ m ≤ 11, which is the exact maximum for 3 ≤ m ≤ 8 (Theorem 25.7)."

F2 (header). "Theorems 25.6 and 25.7 are computer-assisted. Everything in sections 1–5 was checked in an independent cold review in a
fresh session, with the reviewer's own code throughout (`referee/`); section 6 was added after that review and has not been reviewed
separately." → "Theorems 25.6 and 25.7 are computer-assisted, and the sign-map form of Lemma 25.2 is proved by exhaustive enumeration.
Sections 1–5 were checked in an independent cold review in a fresh session, with the reviewer's own code throughout (`referee/`); the
second encoder of Theorem 25.7 (`code/p320_cyclic_sat.py`) and section 6 were added after that review. The write-up as a whole was then
audited by a second referee in a fresh session (`referee/writeup/`: report, a third encoder for Theorem 25.7, own recounts of every
witness, an own Alexander-polynomial method for section 6)." (If `referee/writeup/` is not shipped, end the sentence at "after that
review" and keep "section 6 has not been reviewed separately".)

F3 (Lemma 25.2). Add after the identity: "(For real vectors: the four faces with these signs are the boundary of the oriented 3-cell
cone T, and the intersection number of the arc with that boundary is the right side.)"; "(3,840 maps, exhaustive)" → "(3,840 maps,
exhaustive; `code/p317_tetra_chi.py` and the reviewer's own enumeration)"; "So in a relaxation it is available for exactly those T whose
6-set carries all its relations." → "So in a relaxation it is available for every T whose 6-set carries all its relations (sufficient;
dropping any single relation still leaves the identity true, so this condition is not shown to be necessary)."

F4 (Lemma 25.3 and §7). "exist for c = 2, …, 6, in R³ (`referee/sharp_triangle_examples.json`)." → "exist for c = 2, …, 6, in R³ (explicit
construction `sharp(c)` in `referee/scripts/c4_check.py`; coordinates in `referee/sharp_triangle_examples.json`)." — and add the c = 5, 6
entries to that JSON (file provided), or write "coordinates for c = 2, 3, 4 in …".

F5 (Theorem 25.4, optional). After the statement: "(The condition on the vertices of B is only for the proof: a small move of B takes
them off S without changing lk.)" In §1 after the definition of F_A: "(Any other 2-chain with boundary A gives the same number, since
H₂(S³) = 0.)"

F6 (flat model). "then as ε → 0 the gain of a column is ±D at the point where its arc crosses the sphere, and a path of k columns gains
at most j⌈k/2⌉ + ⌊k/2⌋." → "then as ε → 0 the gain of a column is ±D(−x), where x is the point at which the arc J → K crosses the sphere
(so −x is where the arc −J → −K of Lemma 25.1 crosses it) and the sign depends on the orientation of the frame in which D is computed
(cold review, C4; `code/p318_roundtrip_flat.py`). Since consecutive differences of D are at most j + 1 (as in the proof of Theorem 25.4)
and |D| ≤ j for the fan from A₀, a path of k columns then gains at most j⌈k/2⌉ + ⌊k/2⌋."

F7 (Theorem 25.6 (ii)). "(ii) For a real hexagon and real columns c₀, c₁, … in general position, the signs of the determinants give a
path in this chain whose step weights are at least the true gains w(c_{t−1}, c_t) over rows 1–4 (checked on 300,000 real steps,
`c6_real_vs_chain.py`)." → "(ii) For a real hexagon and real columns c₀, c₁, … in general position, the signs of the determinants
satisfy every GP relation, so they give a path in this chain; its step weights are at least the true gains w(c_{t−1}, c_t) over rows
1–4, because rows 1–3 are counted exactly, a real positive row-4 sink implies the three literals, and a real negative row-4 sink (−1)
is counted 0 (also checked on 300,000 real steps, `referee/scripts/c6_real_vs_chain.py`)."

F8 (Theorem 25.7 proof). "`referee/scripts/c6_sat_cyclic.py`); every real pair in general position gives such a sign map, and
Proposition 25.5 applies. Attainment: explicit coordinates in `referee/c6_break_n6.json` (S³) and `referee/c6_break_R3_n6.json` (R³),
linking numbers recounted by three methods (join degree, fan count by the reviewer, fan count by us). ∎" → "`referee/scripts/
c6_sat_cyclic.py`), and a third one for m ≤ 6 (`referee/writeup/ref3_cyclic_z3.py`); every real pair in general position gives such a
sign map, and Proposition 25.5 applies; the sign of lk and the general-position hypothesis are handled as in (iv) above. Attainment:
explicit coordinates in `referee/c6_break_n6.json` (S³) and `referee/c6_break_R3_n6.json` (R³), linking numbers recounted by the
reviewer (join degree at three points and fan count, stored in the files), by the crossing count of `code/p321_linktype.py` for
m = 3, 4, 5 (`logs/p321.log`), and by the write-up referee (projections, fan count, join degree, `referee/writeup/ref_lk_R3.py`). ∎"

F9 (§5 after 25.7). "m − 1 for m = 3, …, 10 (reviewer's encoder only). Every value found, here and in section 3, equals" → "m − 1 for
m = 3, …, 10 (reviewer's encoder only; the third encoder agrees for the octagon and the quadrilateral at m = 3, 4); these values are
attained by the planar octagons (m = 3..6) and planar quadrilaterals (m = 3..8) of section 3, so they are the exact maxima there. Every
value found, here and in section 3 (where the values are search maxima, i.e. lower bounds for the true maxima), equals"

F10 (§6 link types). "(three projections each; `code/p321_linktype.py`, `logs/p321.log`)" → "(two projections each,
`code/p321_linktype.py`, `logs/p321.log`; three more projections by an independent method, Alexander's region matrix,
`referee/writeup/ref_alex_regions.py`)"; after "(t−1)(t⁴+1)(t⁶+t³+1) for m = 5." add "; the m = 5 polynomial also differs from that of the
other two-component torus link with lk = 6, T(4,6)."; replace "We did not identify the links." by "SnapPy's census identifies the
exterior of the m = 3 link with that of L6a2 (6²₂) and the exterior of the m = 4 link with that of L11n253; the m = 5 exterior is not in
the census (`referee/writeup/`)." Section heading: "(added after the cold review; not reviewed separately)" → "(added after the cold
review; checked by the write-up review only)".

F11 (§6 rung 3, optional). "lie close to one great 2-sphere and the columns alternate" → "lie close to one great 2-sphere (smallest
singular value of the 8 × 4 base matrix 0.18–0.34 against ≥ 0.98 for the other three; heights at most 0.19 for unit vectors) and the
columns alternate".

F12 (§6 uniform law). "(it is proved for j = 2; for j = 3 up to k = 9)" → "(it is proved for j = 2; for j = 3 up to k = 9, Addendum 24)".

F13 (§7). "is cited there for examples with lk close to mn/4." → "is cited there for a family of two-component links ("doubles" of torus
knots) with s = 2 + 2√(1 + 4·lk) sticks in total, i.e. lk = mn/4 − m/2 when both components have m sticks." Add the Karadayi and Adams
sentences (text in the returned README). "Proposition 25.5 is the spherical form of a known formula (J. Viro (Drobotukhina),
arXiv:math/0405364)." → "Proposition 25.5 is the S³ analogue of a formula of J. Viro (Drobotukhina), *Linking number in a projective
space as the degree of a map*, arXiv:math/0405364 (the linking number in RP³ as half the degree of a map from a configuration space of
pairs of points)." "(several sources were seen only as abstracts or through a reading tool)" → "(several sources, Hsu's report and
Karadayi's thesis among them, were seen only as abstracts or through a reading tool)".

F14 (§8). Add "attainment of ⌊3m/2⌋ − 1 for m = 9, 10, 11" and "the link types of section 6 beyond what the census identification says".

F15 (§9 and package). Remove `code/__pycache__/` and its SHA256SUMS line; add to `referee/`: "The report refers to the review package of
that day (`CLAIMS.md`, context scripts), which is not reproduced here; `c4_check.py`, `c7_check.py`, `c8_check.py` read that package's
paths and `c6_real_vs_chain.py` reads the files that `c6_chain_own.py` writes to `/tmp`." Optionally the p318 patch of item 5.

## Files in the returned zip (`referee-writeup-2026-12-09.zip`, folder `writeup/`)

`writeup-review-REPORT-2026-12-09.md` (this report); `README.md` (corrected, all fixes built in; F2/F8/F10 assume `referee/writeup/` is
shipped); `ref3_cyclic_z3.py` (third encoder; `ref3_z3.out`); `ref_lk_R3.py`, `ref_lk_S3.py` (own linking-number recounts; `.out`);
`ref_alex_regions.py` (own Alexander polynomials, census identification; `ref_alex.out`); `ref_rung3_witnesses.py` (`ref_rung3.out`);
`sharp_triangle_examples_c2to6.json`; re-run outputs `c6_chain_own.out`, `c6_sat_cyclic.out`, `p320_rerun.out`, `run_p316.log`,
`run_p317.log`, `run_p318.log`, `run_p319.log`, `run_p321.log`. Needs: numpy, sympy, z3-solver, python-sat, snappy (spherogram).
Run each script with the JSON path as its argument (e.g. `python3 ref_lk_R3.py <folder>/referee/c6_break_R3_n6.json`);
`ref3_cyclic_z3.py n m T`.

## Suggested next path

1. Apply F1–F15 (all in the returned README), drop `__pycache__`, add the five-entry sharp-triangle JSON, decide whether to ship
   `referee/writeup/`, regenerate SHA256SUMS, publish.
2. Cheap upgrade of Theorem 25.7's scope that the shipped artifacts already support: state the octagon exact maxima 4, 7, 8, 11 for
   m = 3..6 and the quadrilateral m − 1 for m = 3..8 as theorems (F9 does this in one sentence).
3. Mathematics: the "−1" for all m (closed-polygon constraint; the reviewer's periodic-potential idea) and the octagon all-k law.
4. Literature follow-up: read Karadayi §3.4 and Hsu's §4.3 in the PDFs themselves before the addendum quotes them.
